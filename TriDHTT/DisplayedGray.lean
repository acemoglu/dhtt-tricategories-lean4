/-
  TriDHTT — Display Maps (`GrayDisplay`), Pullback Substitution, and Σ-Types
  Provides a display-map / comprehension-category foundation over Gray-categories
  for Dependent Directed Homotopy Type Theory:
    1. Strict category of contexts (`GrayCategory`, `StrictGrayFunctor`, `terminal`).
    2. `DisplayedStrict2Cat` and its total `Strict2Cat`.
    3. `GrayDisplay Γ` (display functors `total → Γ`) whose total space induces
       a weak `GPSTricategory` via `TotalGray.toGPSTricategory`.
    4. Strict pullback reindexing `GrayDisplay.pullback σ A`, term substitution
       `GraySection.subst σ t` (`GraySection.subst_snd`), and canonical coherence
       isomorphisms `PullbackGray.idIso` (`A[id] ≅ A`) and `PullbackGray.compIso`
       (`A[σ ∘ τ] ≅ A[σ][τ]`).
    5. `GraySection Γ A`, weakening, dependent Σ-types `SigmaGray A B` with
       exact β/η laws, and external Type-valued hom families `GlobularHom₁/₂/₃`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.GrayToGPS

namespace TriDHTT

/-! ## 1. Strict Category of Contexts (`GrayCategory` + `StrictGrayFunctor`) -/

/-- A full strict Gray-functor preserving horizontal 3-cell composition inside hom
2-categories (`map_hcomp₃`) as well as outer 3-cell whiskering (`map_whiskerL₃`,
`map_whiskerR₃`). Forms the morphisms (substitutions) of the category of contexts. -/
structure StrictGrayFunctor (G H : GrayCategory) extends GrayFunctor G H where
  map_hcomp₃ : ∀ {a b : G.Obj} {f₁ f₂ f₃ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ f₂ f₃} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂),
    (H.hom (map₀ a) (map₀ b)).vcomp
      ((H.hom (map₀ a) (map₀ b)).eqToHom₂ (map_vcomp₂ β₂ α₂))
      (map₃ ((G.hom a b).hcomp Ψ Φ)) =
    (H.hom (map₀ a) (map₀ b)).vcomp
      ((H.hom (map₀ a) (map₀ b)).hcomp (map₃ Ψ) (map₃ Φ))
      ((H.hom (map₀ a) (map₀ b)).eqToHom₂ (map_vcomp₂ β₁ α₁))
  map_whiskerL₃ : ∀ {a b c : G.Obj} (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
    {α α' : G.Hom₂ f f'} (Φ : G.Hom₃ α α'),
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ (map_whiskerL₂ g α'))
      ((H.hom (map₀ a) (map₀ c)).whiskerL (H.eqToHom₂ (map_comp₁ g f'))
        (map₃ (G.whiskerL₃ g Φ))) =
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).whiskerR (H.whiskerL₃ (map₁ g) (map₃ Φ))
        (H.eqToHom₂ (map_comp₁ g f)))
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ (map_whiskerL₂ g α))
  map_whiskerR₃ : ∀ {a b c : G.Obj} {g g' : G.Hom₁ b c}
    {β β' : G.Hom₂ g g'} (Ψ : G.Hom₃ β β') (f : G.Hom₁ a b),
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ (map_whiskerR₂ β' f))
      ((H.hom (map₀ a) (map₀ c)).whiskerL (H.eqToHom₂ (map_comp₁ g' f))
        (map₃ (G.whiskerR₃ Ψ f))) =
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).whiskerR (H.whiskerR₃ (map₃ Ψ) (map₁ f))
        (H.eqToHom₂ (map_comp₁ g f)))
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ (map_whiskerR₂ β f))

namespace StrictGrayFunctor

private theorem id_whiskerL_eq_whiskerR (K : Strict2Cat) {f g : K.Obj}
    {α₁ α₂ : K.Hom f g} (Φ : K.Hom2 α₁ α₂)
    (h1 : K.comp₁ (K.id₁ g) α₁ = K.comp₁ α₁ (K.id₁ f))
    (h2 : K.comp₁ (K.id₁ g) α₂ = K.comp₁ α₂ (K.id₁ f)) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.id₁ g) Φ) =
      K.vcomp (K.whiskerR Φ (K.id₁ f)) (K.eqToHom₂ h1) := by
  have h1' : K.eqToHom₂ h1 =
      K.vcomp (K.eqToHom₂ (K.comp₁_id α₁).symm) (K.eqToHom₂ (K.id_comp₁ α₁)) := by
    rw [K.toStrict2CatCore.eqToHom₂_trans]
  have h2' : K.eqToHom₂ h2 =
      K.vcomp (K.eqToHom₂ (K.comp₁_id α₂).symm) (K.eqToHom₂ (K.id_comp₁ α₂)) := by
    rw [K.toStrict2CatCore.eqToHom₂_trans]
  rw [h1', h2']
  have hL := K.id_hcomp Φ
  have hR := K.hcomp_id_right Φ
  change K.vcomp (K.vcomp (K.eqToHom₂ (K.comp₁_id α₂).symm) (K.eqToHom₂ (K.id_comp₁ α₂)))
      (K.hcomp (K.id₂ (K.id₁ g)) Φ) =
    K.vcomp (K.hcomp Φ (K.id₂ (K.id₁ f)))
      (K.vcomp (K.eqToHom₂ (K.comp₁_id α₁).symm) (K.eqToHom₂ (K.id_comp₁ α₁)))
  rw [K.vcomp_assoc, hL, ← K.vcomp_assoc]
  have hR' := congrArg (fun x => K.vcomp (K.eqToHom₂ (K.comp₁_id α₂).symm) x) hR
  rw [← K.vcomp_assoc, K.toStrict2CatCore.eqToHom₂_trans,
      Strict2CatCore.eqToHom₂_refl, K.id_vcomp] at hR'
  have hR'' := congrArg (fun x => K.vcomp x (K.eqToHom₂ (K.comp₁_id α₁).symm)) hR'
  rw [K.vcomp_assoc, K.vcomp_assoc, K.toStrict2CatCore.eqToHom₂_trans,
      Strict2CatCore.eqToHom₂_refl, K.vcomp_id] at hR''
  have hR''' := congrArg (fun x => K.vcomp x (K.eqToHom₂ (K.id_comp₁ α₁))) hR''
  rw [K.vcomp_assoc, K.vcomp_assoc] at hR'''
  rw [K.vcomp_assoc]
  exact hR'''.symm

/-- Identity strict Gray-functor on `G`. -/
def id (G : GrayCategory) : StrictGrayFunctor G G where
  map₀ := fun a => a
  map₁ := fun {_ _} f => f
  map₂ := fun {_ _ _ _} α => α
  map₃ := fun {_ _ _ _ _ _} Φ => Φ
  map_id₁ := fun _ => rfl
  map_comp₁ := fun {_ _ _} _ _ => rfl
  map_id₂ := fun {_ _} _ => rfl
  map_vcomp₂ := fun {_ _ _ _ _} _ _ => rfl
  map_id₃ := fun {_ _ _ _} _ => rfl
  map_vcomp₃ := fun {_ _ _ _ _ _ _} _ _ => rfl
  map_whiskerL₂ := fun {_ _ _} g {_ _} α => by
    simp only [GrayCore.eqToHom₂_refl, (G.hom _ _).id_comp₁, (G.hom _ _).comp₁_id]
  map_whiskerR₂ := fun {_ _ _} {_ _} β f => by
    simp only [GrayCore.eqToHom₂_refl, (G.hom _ _).id_comp₁, (G.hom _ _).comp₁_id]
  map_inter := fun {_ _ _ _ _ _ _} β α hsrc htgt =>
    id_whiskerL_eq_whiskerR (G.hom _ _) (G.inter β α) hsrc htgt
  map_hcomp₃ := fun {_ _ _ _ _ _ _ _ _} Ψ Φ => by
    simp only [Strict2CatCore.eqToHom₂_refl, (G.hom _ _).id_vcomp, (G.hom _ _).vcomp_id]
  map_whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ =>
    id_whiskerL_eq_whiskerR (G.hom _ _) (G.whiskerL₃ g Φ) _ _
  map_whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f =>
    id_whiskerL_eq_whiskerR (G.hom _ _) (G.whiskerR₃ Ψ f) _ _

/-- Helper: `StrictGrayFunctor.map₂` preserves `eqToHom₂`. -/
theorem map₂_eqToHom₂ {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a b : G.Obj} {f g : G.Hom₁ a b} (h : f = g) :
    F.map₂ (G.eqToHom₂ h) = H.eqToHom₂ (congrArg F.map₁ h) := by
  cases h; exact F.map_id₂ f

/-- Helper: `StrictGrayFunctor.map₃` preserves `eqToHom₃`. -/
theorem map₃_eqToHom₃ {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a b : G.Obj} {f g : G.Hom₁ a b} {α β : G.Hom₂ f g} (h : α = β) :
    F.map₃ (G.eqToHom₃ h) = H.eqToHom₃ (congrArg F.map₂ h) := by
  cases h; exact F.map_id₃ α

/-- Helper: `StrictGrayFunctor.map₃` commutes with `whiskerL` inside hom 2-categories. -/
theorem map₃_whiskerL {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a b : G.Obj} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ f₂ f₃) {α₁ α₂ : G.Hom₂ f₁ f₂} (Φ : G.Hom₃ α₁ α₂) :
    (H.hom (F.map₀ a) (F.map₀ b)).vcomp
      ((H.hom (F.map₀ a) (F.map₀ b)).eqToHom₂ (F.map_vcomp₂ β α₂))
      (F.map₃ ((G.hom a b).whiskerL β Φ)) =
    (H.hom (F.map₀ a) (F.map₀ b)).vcomp
      ((H.hom (F.map₀ a) (F.map₀ b)).whiskerL (F.map₂ β) (F.map₃ Φ))
      ((H.hom (F.map₀ a) (F.map₀ b)).eqToHom₂ (F.map_vcomp₂ β α₁)) := by
  have h := F.map_hcomp₃ ((G.hom a b).id₂ β) Φ
  rw [F.map_id₃] at h
  exact h

/-- Helper: `StrictGrayFunctor.map₃` commutes with `whiskerR` inside hom 2-categories. -/
theorem map₃_whiskerR {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a b : G.Obj} {f₁ f₂ f₃ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ f₂ f₃} (Ψ : G.Hom₃ β₁ β₂) (α : G.Hom₂ f₁ f₂) :
    (H.hom (F.map₀ a) (F.map₀ b)).vcomp
      ((H.hom (F.map₀ a) (F.map₀ b)).eqToHom₂ (F.map_vcomp₂ β₂ α))
      (F.map₃ ((G.hom a b).whiskerR Ψ α)) =
    (H.hom (F.map₀ a) (F.map₀ b)).vcomp
      ((H.hom (F.map₀ a) (F.map₀ b)).whiskerR (F.map₃ Ψ) (F.map₂ α))
      ((H.hom (F.map₀ a) (F.map₀ b)).eqToHom₂ (F.map_vcomp₂ β₁ α)) := by
  have h := F.map_hcomp₃ Ψ ((G.hom a b).id₂ α)
  rw [F.map_id₃] at h
  exact h

private theorem cancel_id_nat_square (M : Strict2Cat)
    {x₁ x₂ : M.Obj} {A₁ A₂ : M.Hom x₁ x₂} {P Q : M.Hom2 A₁ A₂}
    (e1 : M.comp₁ (M.id₁ x₂) A₁ = M.comp₁ A₁ (M.id₁ x₁))
    (e2 : M.comp₁ (M.id₁ x₂) A₂ = M.comp₁ A₂ (M.id₁ x₁))
    (heq : M.vcomp (M.eqToHom₂ e2) (M.whiskerL (M.id₁ x₂) P) =
      M.vcomp (M.whiskerR Q (M.id₁ x₁)) (M.eqToHom₂ e1)) : P = Q := by
  have hL := id_whiskerL_eq_whiskerR M P e1 e2
  have hEq := hL.symm.trans heq
  have hEq2 := congrArg (fun t => M.vcomp (M.eqToHom₂ (M.comp₁_id A₂))
    (M.vcomp t (M.eqToHom₂ e1.symm))) hEq
  rw [M.vcomp_assoc, M.vcomp_assoc, M.toStrict2CatCore.eqToHom₂_trans,
      Strict2CatCore.eqToHom₂_refl, M.vcomp_id, M.vcomp_id] at hEq2
  change M.vcomp (M.eqToHom₂ (M.comp₁_id A₂)) (M.hcomp P (M.id₂ (M.id₁ x₁))) =
    M.vcomp (M.eqToHom₂ (M.comp₁_id A₂)) (M.hcomp Q (M.id₂ (M.id₁ x₁))) at hEq2
  rw [M.hcomp_id_right P, M.hcomp_id_right Q] at hEq2
  have hEq3 := congrArg (fun t => M.vcomp t (M.eqToHom₂ (M.comp₁_id A₁).symm)) hEq2
  rw [M.vcomp_assoc, M.vcomp_assoc, M.toStrict2CatCore.eqToHom₂_trans,
      Strict2CatCore.eqToHom₂_refl, M.vcomp_id, M.vcomp_id] at hEq3
  exact hEq3

/-- Helper: combining two naturality squares inside a `Strict2Cat`. -/
private theorem paste_nat_square (M : Strict2Cat)
    {x₁ x₂ y₁ y₂ z₁ z₂ : M.Obj}
    (qL : x₂ = y₂) (qR : y₂ = z₂) (pL : x₁ = y₁) (pR : y₁ = z₁)
    {A₁ A₂ : M.Hom x₁ x₂} {B₁ B₂ : M.Hom y₁ y₂} {C₁ C₂ : M.Hom z₁ z₂}
    (ΦA : M.Hom2 A₁ A₂) (ΦB : M.Hom2 B₁ B₂) (ΦC : M.Hom2 C₁ C₂)
    (h1 : M.comp₁ (M.eqToHom₁ qL) A₁ = M.comp₁ B₁ (M.eqToHom₁ pL))
    (h2 : M.comp₁ (M.eqToHom₁ qL) A₂ = M.comp₁ B₂ (M.eqToHom₁ pL))
    (k1 : M.comp₁ (M.eqToHom₁ qR) B₁ = M.comp₁ C₁ (M.eqToHom₁ pR))
    (k2 : M.comp₁ (M.eqToHom₁ qR) B₂ = M.comp₁ C₂ (M.eqToHom₁ pR))
    (hAB : M.vcomp (M.eqToHom₂ h2) (M.whiskerL (M.eqToHom₁ qL) ΦA) =
      M.vcomp (M.whiskerR ΦB (M.eqToHom₁ pL)) (M.eqToHom₂ h1))
    (hBC : M.vcomp (M.eqToHom₂ k2) (M.whiskerL (M.eqToHom₁ qR) ΦB) =
      M.vcomp (M.whiskerR ΦC (M.eqToHom₁ pR)) (M.eqToHom₂ k1))
    (m1 : M.comp₁ (M.eqToHom₁ (qL.trans qR)) A₁ = M.comp₁ C₁ (M.eqToHom₁ (pL.trans pR)))
    (m2 : M.comp₁ (M.eqToHom₁ (qL.trans qR)) A₂ = M.comp₁ C₂ (M.eqToHom₁ (pL.trans pR))) :
    M.vcomp (M.eqToHom₂ m2) (M.whiskerL (M.eqToHom₁ (qL.trans qR)) ΦA) =
      M.vcomp (M.whiskerR ΦC (M.eqToHom₁ (pL.trans pR))) (M.eqToHom₂ m1) := by
  cases qL; cases qR; cases pL; cases pR
  have h1' : A₁ = B₁ := by
    have t := h1
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at t
    rw [M.id_comp₁, M.comp₁_id] at t; exact t
  have h2' : A₂ = B₂ := by
    have t := h2
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at t
    rw [M.id_comp₁, M.comp₁_id] at t; exact t
  have k1' : B₁ = C₁ := by
    have t := k1
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at t
    rw [M.id_comp₁, M.comp₁_id] at t; exact t
  have k2' : B₂ = C₂ := by
    have t := k2
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at t
    rw [M.id_comp₁, M.comp₁_id] at t; exact t
  cases h1'; cases h2'; cases k1'; cases k2'
  have hAB' : ΦA = ΦB := cancel_id_nat_square M h1 h2 hAB
  have hBC' : ΦB = ΦC := cancel_id_nat_square M k1 k2 hBC
  subst hAB'; subst hBC'
  exact id_whiskerL_eq_whiskerR M ΦA m1 m2

/-- Helper: lift a naturality square from `H` to `K` via `F₂`. -/
private theorem lift_nat_square {H K : GrayCategory} (F₂ : StrictGrayFunctor H K)
    {a c : H.Obj} {x₁ x₂ y₁ y₂ : H.Hom₁ a c}
    (q : x₂ = y₂) (p : x₁ = y₁)
    {A₁ A₂ : H.Hom₂ x₁ x₂} {B₁ B₂ : H.Hom₂ y₁ y₂}
    (ΦA : H.Hom₃ A₁ A₂) (ΦB : H.Hom₃ B₁ B₂)
    (h1 : (H.hom a c).comp₁ (H.eqToHom₂ q) A₁ = (H.hom a c).comp₁ B₁ (H.eqToHom₂ p))
    (h2 : (H.hom a c).comp₁ (H.eqToHom₂ q) A₂ = (H.hom a c).comp₁ B₂ (H.eqToHom₂ p))
    (hsq : (H.hom a c).vcomp ((H.hom a c).eqToHom₂ h2)
        ((H.hom a c).whiskerL (H.eqToHom₂ q) ΦA) =
      (H.hom a c).vcomp ((H.hom a c).whiskerR ΦB (H.eqToHom₂ p))
        ((H.hom a c).eqToHom₂ h1)) :
    (K.hom (F₂.map₀ a) (F₂.map₀ c)).vcomp
      ((K.hom (F₂.map₀ a) (F₂.map₀ c)).eqToHom₂ (by
        rw [← F₂.map₂_eqToHom₂ q, ← F₂.map_vcomp₂, h2, F₂.map_vcomp₂, F₂.map₂_eqToHom₂ p]))
      ((K.hom (F₂.map₀ a) (F₂.map₀ c)).whiskerL (K.eqToHom₂ (congrArg F₂.map₁ q)) (F₂.map₃ ΦA)) =
    (K.hom (F₂.map₀ a) (F₂.map₀ c)).vcomp
      ((K.hom (F₂.map₀ a) (F₂.map₀ c)).whiskerR (F₂.map₃ ΦB) (K.eqToHom₂ (congrArg F₂.map₁ p)))
      ((K.hom (F₂.map₀ a) (F₂.map₀ c)).eqToHom₂ (by
        rw [← F₂.map₂_eqToHom₂ q, ← F₂.map_vcomp₂, h1, F₂.map_vcomp₂, F₂.map₂_eqToHom₂ p])) := by
  cases q; cases p
  let M := K.hom (F₂.map₀ a) (F₂.map₀ c)
  have h1' : A₁ = B₁ := by
    have t := h1
    rw [GrayCore.eqToHom₂_refl, GrayCore.eqToHom₂_refl,
        (H.hom a c).id_comp₁, (H.hom a c).comp₁_id] at t; exact t
  have h2' : A₂ = B₂ := by
    have t := h2
    rw [GrayCore.eqToHom₂_refl, GrayCore.eqToHom₂_refl,
        (H.hom a c).id_comp₁, (H.hom a c).comp₁_id] at t; exact t
  cases h1'; cases h2'
  have hEq : ΦA = ΦB := cancel_id_nat_square (H.hom a c) h1 h2 hsq
  subst hEq
  exact id_whiskerL_eq_whiskerR M (F₂.map₃ ΦA) _ _

/-- Composition of strict Gray-functors (strictly associative and unital). -/
def comp {G H K : GrayCategory}
    (F₂ : StrictGrayFunctor H K) (F₁ : StrictGrayFunctor G H) :
    StrictGrayFunctor G K where
  map₀ := fun a => F₂.map₀ (F₁.map₀ a)
  map₁ := fun {_ _} f => F₂.map₁ (F₁.map₁ f)
  map₂ := fun {_ _ _ _} α => F₂.map₂ (F₁.map₂ α)
  map₃ := fun {_ _ _ _ _ _} Φ => F₂.map₃ (F₁.map₃ Φ)
  map_id₁ := fun a => by rw [F₁.map_id₁, F₂.map_id₁]
  map_comp₁ := fun {_ _ _} g f => by rw [F₁.map_comp₁, F₂.map_comp₁]
  map_id₂ := fun {_ _} f => by rw [F₁.map_id₂, F₂.map_id₂]
  map_vcomp₂ := fun {_ _ _ _ _} α₂ α₁ => by rw [F₁.map_vcomp₂, F₂.map_vcomp₂]
  map_id₃ := fun {_ _ _ _} α => by rw [F₁.map_id₃, F₂.map_id₃]
  map_vcomp₃ := fun {_ _ _ _ _ _ _} Φ₂ Φ₁ => by rw [F₁.map_vcomp₃, F₂.map_vcomp₃]
  map_whiskerL₂ := fun {a _ c} g {f f'} α => by
    let M := K.hom (F₂.map₀ (F₁.map₀ a)) (F₂.map₀ (F₁.map₀ c))
    have h1 := congrArg F₂.map₂ (F₁.map_whiskerL₂ g α)
    rw [F₂.map_vcomp₂, F₂.map_vcomp₂, F₂.map₂_eqToHom₂, F₂.map₂_eqToHom₂] at h1
    have h2 := F₂.map_whiskerL₂ (F₁.map₁ g) (F₁.map₂ α)
    have step : M.comp₁ (K.eqToHom₂ ((congrArg F₂.map₁ (F₁.map_comp₁ g f')).trans (F₂.map_comp₁ _ _)))
        (F₂.map₂ (F₁.map₂ (G.whiskerL₂ g α))) =
      M.comp₁ (K.whiskerL₂ (F₂.map₁ (F₁.map₁ g)) (F₂.map₂ (F₁.map₂ α)))
        (K.eqToHom₂ ((congrArg F₂.map₁ (F₁.map_comp₁ g f)).trans (F₂.map_comp₁ _ _))) := by
      rw [← K.eqToHom₂_trans (congrArg F₂.map₁ (F₁.map_comp₁ g f')) (F₂.map_comp₁ _ _),
          M.assoc₁, h1, ← M.assoc₁, h2, M.assoc₁,
          K.eqToHom₂_trans (congrArg F₂.map₁ (F₁.map_comp₁ g f)) (F₂.map_comp₁ _ _)]
    exact step
  map_whiskerR₂ := fun {a _ c g g'} β f => by
    let M := K.hom (F₂.map₀ (F₁.map₀ a)) (F₂.map₀ (F₁.map₀ c))
    have h1 := congrArg F₂.map₂ (F₁.map_whiskerR₂ β f)
    rw [F₂.map_vcomp₂, F₂.map_vcomp₂, F₂.map₂_eqToHom₂, F₂.map₂_eqToHom₂] at h1
    have h2 := F₂.map_whiskerR₂ (F₁.map₂ β) (F₁.map₁ f)
    have step : M.comp₁ (K.eqToHom₂ ((congrArg F₂.map₁ (F₁.map_comp₁ g' f)).trans (F₂.map_comp₁ _ _)))
        (F₂.map₂ (F₁.map₂ (G.whiskerR₂ β f))) =
      M.comp₁ (K.whiskerR₂ (F₂.map₂ (F₁.map₂ β)) (F₂.map₁ (F₁.map₁ f)))
        (K.eqToHom₂ ((congrArg F₂.map₁ (F₁.map_comp₁ g f)).trans (F₂.map_comp₁ _ _))) := by
      rw [← K.eqToHom₂_trans (congrArg F₂.map₁ (F₁.map_comp₁ g' f)) (F₂.map_comp₁ _ _),
          M.assoc₁, h1, ← M.assoc₁, h2, M.assoc₁,
          K.eqToHom₂_trans (congrArg F₂.map₁ (F₁.map_comp₁ g f)) (F₂.map_comp₁ _ _)]
    exact step
  map_inter := fun {_ _ _ _ _ _ _} β α hsrc htgt => by
    have hsrc₁ := F₁.toGrayFunctor.map_interSrc β α
    have htgt₁ := F₁.toGrayFunctor.map_interTgt β α
    have hsrc₂ := F₂.toGrayFunctor.map_interSrc (F₁.map₂ β) (F₁.map₂ α)
    have htgt₂ := F₂.toGrayFunctor.map_interTgt (F₁.map₂ β) (F₁.map₂ α)
    have hAB := lift_nat_square F₂ (F₁.map_comp₁ _ _) (F₁.map_comp₁ _ _)
      (F₁.map₃ (G.inter β α)) (H.inter (F₁.map₂ β) (F₁.map₂ α))
      hsrc₁ htgt₁ (F₁.map_inter β α hsrc₁ htgt₁)
    exact paste_nat_square (K.hom _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ _ _)) (F₂.map_comp₁ _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ _ _)) (F₂.map_comp₁ _ _)
      (F₂.map₃ (F₁.map₃ (G.inter β α)))
      (F₂.map₃ (H.inter (F₁.map₂ β) (F₁.map₂ α)))
      (K.inter (F₂.map₂ (F₁.map₂ β)) (F₂.map₂ (F₁.map₂ α)))
      _ _ hsrc₂ htgt₂ hAB (F₂.map_inter (F₁.map₂ β) (F₁.map₂ α) hsrc₂ htgt₂)
      hsrc htgt
  map_hcomp₃ := fun {a b _ _ _ β₁ β₂ α₁ α₂} Ψ Φ => by
    let M := K.hom (F₂.map₀ (F₁.map₀ a)) (F₂.map₀ (F₁.map₀ b))
    have h1 := congrArg F₂.map₃ (F₁.map_hcomp₃ Ψ Φ)
    rw [F₂.map_vcomp₃, F₂.map_vcomp₃, F₂.map₃_eqToHom₃, F₂.map₃_eqToHom₃] at h1
    have h2 := F₂.map_hcomp₃ (F₁.map₃ Ψ) (F₁.map₃ Φ)
    have htr2 : M.eqToHom₂ ((congrArg F₂.map₂ (F₁.map_vcomp₂ β₂ α₂)).trans (F₂.map_vcomp₂ _ _)) =
        M.vcomp (M.eqToHom₂ (F₂.map_vcomp₂ _ _)) (M.eqToHom₂ (congrArg F₂.map₂ (F₁.map_vcomp₂ β₂ α₂))) := by
      rw [M.toStrict2CatCore.eqToHom₂_trans]
    have step : M.vcomp (M.eqToHom₂ ((congrArg F₂.map₂ (F₁.map_vcomp₂ β₂ α₂)).trans (F₂.map_vcomp₂ _ _)))
        (F₂.map₃ (F₁.map₃ ((G.hom a b).hcomp Ψ Φ))) =
      M.vcomp (M.hcomp (F₂.map₃ (F₁.map₃ Ψ)) (F₂.map₃ (F₁.map₃ Φ)))
        (M.eqToHom₂ ((congrArg F₂.map₂ (F₁.map_vcomp₂ β₁ α₁)).trans (F₂.map_vcomp₂ _ _))) := by
      rw [htr2, M.vcomp_assoc, h1, ← M.vcomp_assoc, h2, M.vcomp_assoc,
          M.toStrict2CatCore.eqToHom₂_trans]
    exact step
  map_whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ => by
    have hAB := lift_nat_square F₂ (F₁.map_comp₁ g _) (F₁.map_comp₁ g _)
      (F₁.map₃ (G.whiskerL₃ g Φ)) (H.whiskerL₃ (F₁.map₁ g) (F₁.map₃ Φ))
      (F₁.map_whiskerL₂ g _) (F₁.map_whiskerL₂ g _) (F₁.map_whiskerL₃ g Φ)
    exact paste_nat_square (K.hom _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ g _)) (F₂.map_comp₁ _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ g _)) (F₂.map_comp₁ _ _)
      (F₂.map₃ (F₁.map₃ (G.whiskerL₃ g Φ)))
      (F₂.map₃ (H.whiskerL₃ (F₁.map₁ g) (F₁.map₃ Φ)))
      (K.whiskerL₃ (F₂.map₁ (F₁.map₁ g)) (F₂.map₃ (F₁.map₃ Φ)))
      _ _ (F₂.map_whiskerL₂ _ _) (F₂.map_whiskerL₂ _ _)
      hAB (F₂.map_whiskerL₃ (F₁.map₁ g) (F₁.map₃ Φ)) _ _
  map_whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f => by
    have hAB := lift_nat_square F₂ (F₁.map_comp₁ _ f) (F₁.map_comp₁ _ f)
      (F₁.map₃ (G.whiskerR₃ Ψ f)) (H.whiskerR₃ (F₁.map₃ Ψ) (F₁.map₁ f))
      (F₁.map_whiskerR₂ _ f) (F₁.map_whiskerR₂ _ f) (F₁.map_whiskerR₃ Ψ f)
    exact paste_nat_square (K.hom _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ _ f)) (F₂.map_comp₁ _ _)
      (congrArg F₂.map₁ (F₁.map_comp₁ _ f)) (F₂.map_comp₁ _ _)
      (F₂.map₃ (F₁.map₃ (G.whiskerR₃ Ψ f)))
      (F₂.map₃ (H.whiskerR₃ (F₁.map₃ Ψ) (F₁.map₁ f)))
      (K.whiskerR₃ (F₂.map₃ (F₁.map₃ Ψ)) (F₂.map₁ (F₁.map₁ f)))
      _ _ (F₂.map_whiskerR₂ _ _) (F₂.map_whiskerR₂ _ _)
      hAB (F₂.map_whiskerR₃ (F₁.map₃ Ψ) (F₁.map₁ f)) _ _

theorem id_comp {G H : GrayCategory} (F : StrictGrayFunctor G H) :
    comp (id H) F = F := by
  cases F with | mk g _ _ _ => cases g; rfl

theorem comp_id {G H : GrayCategory} (F : StrictGrayFunctor G H) :
    comp F (id G) = F := by
  cases F with | mk g _ _ _ => cases g; rfl

theorem comp_assoc {G H K L : GrayCategory}
    (F₃ : StrictGrayFunctor K L) (F₂ : StrictGrayFunctor H K) (F₁ : StrictGrayFunctor G H) :
    comp (comp F₃ F₂) F₁ = comp F₃ (comp F₂ F₁) := rfl

end StrictGrayFunctor

/-- The terminal Strict 2-Category `1`. -/
def Strict2Cat.terminal : Strict2Cat where
  Obj := Unit
  Hom _ _ := Unit
  Hom2 _ _ := Unit
  id₁ _ := ()
  comp₁ {_ _ _} _ _ := ()
  id_comp₁ {_ _} _ := rfl
  comp₁_id {_ _} _ := rfl
  assoc₁ {_ _ _ _} _ _ _ := rfl
  id₂ {_ _} _ := ()
  vcomp {_ _ _ _ _} _ _ := ()
  id_vcomp {_ _ _ _} _ := rfl
  vcomp_id {_ _ _ _} _ := rfl
  vcomp_assoc {_ _ _ _ _ _} _ _ _ := rfl
  hcomp {_ _ _ _ _ _ _} _ _ := ()
  hcomp_id {_ _ _} _ _ := rfl
  interchange {_ _ _ _ _ _ _ _ _} _ _ _ _ := rfl
  id_hcomp {_ _ _ _} _ := rfl
  hcomp_id_right {_ _ _ _} _ := rfl
  hcomp_assoc {_ _ _ _ _ _ _ _ _ _} _ _ _ := rfl

/-- The terminal Gray-Category `◇` (the empty context in our display-map / pseudo-CwF model). -/
def GrayCategory.terminal : GrayCategory where
  Obj := Unit
  hom _ _ := Strict2Cat.terminal
  id₁ _ := ()
  comp₁ {_ _ _} _ _ := ()
  id_comp₁ {_ _} _ := rfl
  comp₁_id {_ _} _ := rfl
  assoc₁ {_ _ _ _} _ _ _ := rfl
  whiskerL₂ {_ _ _} _ {_ _} _ := ()
  whiskerR₂ {_ _ _ _ _} _ _ := ()
  whiskerL₃ {_ _ _} _ {_ _ _ _} _ := ()
  whiskerR₃ {_ _ _ _ _ _ _} _ _ := ()
  whiskerL₂_id {_ _ _} _ _ := rfl
  whiskerL₂_comp {_ _ _} _ {_ _ _} _ _ := rfl
  whiskerL₃_id {_ _ _} _ {_ _} _ := rfl
  whiskerL₃_vcomp {_ _ _} _ {_ _ _ _ _} _ _ := rfl
  whiskerL₃_hcomp {_ _ _} _ {_ _ _ _ _ _ _} _ _ := rfl
  whiskerR₂_id {_ _ _} _ _ := rfl
  whiskerR₂_comp {_ _ _ _ _ _} _ _ _ := rfl
  whiskerR₃_id {_ _ _ _ _} _ _ := rfl
  whiskerR₃_vcomp {_ _ _ _ _ _ _ _} _ _ _ := rfl
  whiskerR₃_hcomp {_ _ _ _ _ _ _ _ _ _} _ _ _ := rfl
  id_whiskerL₂ {_ _ _ _} _ := rfl
  whiskerR_id₂ {_ _ _ _} _ := rfl
  comp_whiskerL₂ {_ _ _ _} _ _ {_ _} _ := rfl
  whiskerR_comp₂ {_ _ _ _ _ _} _ _ _ := rfl
  whisker_mid₂ {_ _ _ _} _ {_ _} _ _ := rfl
  id_whiskerL₃ {_ _ _ _ _ _} _ := rfl
  whiskerR_id₃ {_ _ _ _ _ _} _ := rfl
  comp_whiskerL₃ {_ _ _ _} _ _ {_ _ _ _} _ := rfl
  whiskerR_comp₃ {_ _ _ _ _ _ _ _} _ _ _ := rfl
  whisker_mid₃ {_ _ _ _} _ {_ _ _ _} _ _ := rfl
  inter {_ _ _ _ _ _ _} _ _ := ()
  interInv {_ _ _ _ _ _ _} _ _ := ()
  inter_inv_comp {_ _ _ _ _ _ _} _ _ := rfl
  inter_comp_inv {_ _ _ _ _ _ _} _ _ := rfl
  inter_natural {_ _ _ _ _ _ _ _ _ _ _} _ _ := rfl
  inter_id_left {_ _ _} _ {_ _} _ := rfl
  inter_id_right {_ _ _ _ _} _ _ := rfl
  inter_comp_left {_ _ _ _ _ _ _ _} _ _ _ := rfl
  inter_comp_right {_ _ _ _ _ _ _ _} _ _ _ := rfl
  inter_whiskerL {_ _ _ _} _ {_ _ _ _} _ _ := rfl
  inter_whiskerR {_ _ _ _ _ _ _ _} _ _ _ := rfl
  inter_whiskerMid {_ _ _ _ _ _} _ _ {_ _} _ := rfl

/-- Unique terminal substitution `G → ◇`. -/
def StrictGrayFunctor.toTerminal (G : GrayCategory) :
    StrictGrayFunctor G GrayCategory.terminal where
  map₀ _ := ()
  map₁ {_ _} _ := ()
  map₂ {_ _ _ _} _ := ()
  map₃ {_ _ _ _ _ _} _ := ()
  map_id₁ _ := rfl
  map_comp₁ {_ _ _} _ _ := rfl
  map_id₂ {_ _} _ := rfl
  map_vcomp₂ {_ _ _ _ _} _ _ := rfl
  map_id₃ {_ _ _ _} _ := rfl
  map_vcomp₃ {_ _ _ _ _ _ _} _ _ := rfl
  map_whiskerL₂ {_ _ _} _ {_ _} _ := rfl
  map_whiskerR₂ {_ _ _ _ _} _ _ := rfl
  map_inter {_ _ _ _ _ _ _} _ _ _ _ := rfl
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} _ _ := rfl
  map_whiskerL₃ {_ _ _} _ {_ _ _ _} _ := rfl
  map_whiskerR₃ {_ _ _ _ _ _ _} _ _ := rfl

/-! ## 2. Displayed Strict 2-Categories (`DisplayedStrict2Cat`) -/

/-- A **Displayed Strict 2-Category** over a base `K : Strict2Cat`.
Every displayed object, 1-morphism, and 2-morphism is strictly boundary-indexed
over the corresponding cell of `K`, with coherence laws stated constructively via `HEq`. -/
structure DisplayedStrict2CatCore (K : Strict2Cat) where
  Obj : K.Obj → Type
  Hom : ∀ {f g : K.Obj}, K.Hom f g → Obj f → Obj g → Type
  Hom2 : ∀ {f g : K.Obj} {α β : K.Hom f g}, K.Hom2 α β →
    ∀ {u : Obj f} {v : Obj g}, Hom α u v → Hom β u v → Type
  id₁ : ∀ {f : K.Obj} (u : Obj f), Hom (K.id₁ f) u u
  comp₁ : ∀ {f g h : K.Obj} {β : K.Hom g h} {α : K.Hom f g}
    {u : Obj f} {v : Obj g} {w : Obj h},
    Hom β v w → Hom α u v → Hom (K.comp₁ β α) u w
  id_comp₁ : ∀ {f g : K.Obj} {α : K.Hom f g} {u : Obj f} {v : Obj g}
    (θ : Hom α u v), HEq (comp₁ (id₁ v) θ) θ
  comp₁_id : ∀ {f g : K.Obj} {α : K.Hom f g} {u : Obj f} {v : Obj g}
    (θ : Hom α u v), HEq (comp₁ θ (id₁ u)) θ
  assoc₁ : ∀ {f g h k : K.Obj} {γ : K.Hom h k} {β : K.Hom g h} {α : K.Hom f g}
    {u : Obj f} {v : Obj g} {w : Obj h} {x : Obj k}
    (γ' : Hom γ w x) (β' : Hom β v w) (α' : Hom α u v),
    HEq (comp₁ (comp₁ γ' β') α') (comp₁ γ' (comp₁ β' α'))
  id₂ : ∀ {f g : K.Obj} {α : K.Hom f g} {u : Obj f} {v : Obj g}
    (θ : Hom α u v), Hom2 (K.id₂ α) θ θ
  vcomp : ∀ {f g : K.Obj} {α β γ : K.Hom f g} {Ψ : K.Hom2 β γ} {Φ : K.Hom2 α β}
    {u : Obj f} {v : Obj g} {θ₁ : Hom α u v} {θ₂ : Hom β u v} {θ₃ : Hom γ u v},
    Hom2 Ψ θ₂ θ₃ → Hom2 Φ θ₁ θ₂ → Hom2 (K.vcomp Ψ Φ) θ₁ θ₃
  id_vcomp : ∀ {f g : K.Obj} {α β : K.Hom f g} {Φ : K.Hom2 α β}
    {u : Obj f} {v : Obj g} {θ₁ : Hom α u v} {θ₂ : Hom β u v}
    (Ξ : Hom2 Φ θ₁ θ₂), HEq (vcomp (id₂ θ₂) Ξ) Ξ
  vcomp_id : ∀ {f g : K.Obj} {α β : K.Hom f g} {Φ : K.Hom2 α β}
    {u : Obj f} {v : Obj g} {θ₁ : Hom α u v} {θ₂ : Hom β u v}
    (Ξ : Hom2 Φ θ₁ θ₂), HEq (vcomp Ξ (id₂ θ₁)) Ξ
  vcomp_assoc : ∀ {f g : K.Obj} {α β γ δ : K.Hom f g}
    {Θ : K.Hom2 γ δ} {Ψ : K.Hom2 β γ} {Φ : K.Hom2 α β}
    {u : Obj f} {v : Obj g}
    {θ₁ : Hom α u v} {θ₂ : Hom β u v} {θ₃ : Hom γ u v} {θ₄ : Hom δ u v}
    (Θ' : Hom2 Θ θ₃ θ₄) (Ψ' : Hom2 Ψ θ₂ θ₃) (Φ' : Hom2 Φ θ₁ θ₂),
    HEq (vcomp (vcomp Θ' Ψ') Φ') (vcomp Θ' (vcomp Ψ' Φ'))
  hcomp : ∀ {f g h : K.Obj} {β₁ β₂ : K.Hom g h} {α₁ α₂ : K.Hom f g}
    {Ψ : K.Hom2 β₁ β₂} {Φ : K.Hom2 α₁ α₂}
    {u : Obj f} {v : Obj g} {w : Obj h}
    {ψ₁ : Hom β₁ v w} {ψ₂ : Hom β₂ v w} {φ₁ : Hom α₁ u v} {φ₂ : Hom α₂ u v},
    Hom2 Ψ ψ₁ ψ₂ → Hom2 Φ φ₁ φ₂ → Hom2 (K.hcomp Ψ Φ) (comp₁ ψ₁ φ₁) (comp₁ ψ₂ φ₂)
  hcomp_id : ∀ {f g h : K.Obj} {β : K.Hom g h} {α : K.Hom f g}
    {u : Obj f} {v : Obj g} {w : Obj h} (ψ : Hom β v w) (φ : Hom α u v),
    HEq (hcomp (id₂ ψ) (id₂ φ)) (id₂ (comp₁ ψ φ))
  interchange : ∀ {f g h : K.Obj}
    {β₁ β₂ β₃ : K.Hom g h} {α₁ α₂ α₃ : K.Hom f g}
    {Ψ₂ : K.Hom2 β₂ β₃} {Ψ₁ : K.Hom2 β₁ β₂} {Φ₂ : K.Hom2 α₂ α₃} {Φ₁ : K.Hom2 α₁ α₂}
    {u : Obj f} {v : Obj g} {w : Obj h}
    {ψ₁ : Hom β₁ v w} {ψ₂ : Hom β₂ v w} {ψ₃ : Hom β₃ v w}
    {φ₁ : Hom α₁ u v} {φ₂ : Hom α₂ u v} {φ₃ : Hom α₃ u v}
    (Ψ₂' : Hom2 Ψ₂ ψ₂ ψ₃) (Ψ₁' : Hom2 Ψ₁ ψ₁ ψ₂)
    (Φ₂' : Hom2 Φ₂ φ₂ φ₃) (Φ₁' : Hom2 Φ₁ φ₁ φ₂),
    HEq (vcomp (hcomp Ψ₂' Φ₂') (hcomp Ψ₁' Φ₁'))
        (hcomp (vcomp Ψ₂' Ψ₁') (vcomp Φ₂' Φ₁'))

namespace DisplayedStrict2CatCore

/-- Displayed `eqToHom₁` over `K.eqToHom₁ h` (100% constructive). -/
def dispEqToHom₁ {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {f g : K.Obj} {h : f = g} {u : D.Obj f} {v : D.Obj g} (hu : HEq u v) :
    D.Hom (K.eqToHom₁ h) u v := by
  cases h
  have hu' : u = v := eq_of_heq hu
  cases hu'
  exact D.id₁ u

/-- Displayed `eqToHom₂` over `K.eqToHom₂ h` (100% constructive). -/
def dispEqToHom₂ {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {f g : K.Obj} {α β : K.Hom f g} {h : α = β}
    {u : D.Obj f} {v : D.Obj g} {θ : D.Hom α u v} {ψ : D.Hom β u v}
    (hθ : HEq θ ψ) : D.Hom2 (K.eqToHom₂ h) θ ψ := by
  cases h
  have hθ' : θ = ψ := eq_of_heq hθ
  cases hθ'
  exact D.id₂ θ

/-- Displayed left whiskering inside `D`. -/
def whiskerL {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {f g h : K.Obj} {β : K.Hom g h} {α₁ α₂ : K.Hom f g} {Φ : K.Hom2 α₁ α₂}
    {u : D.Obj f} {v : D.Obj g} {w : D.Obj h}
    (ψ : D.Hom β v w) {φ₁ : D.Hom α₁ u v} {φ₂ : D.Hom α₂ u v}
    (Φ' : D.Hom2 Φ φ₁ φ₂) :
    D.Hom2 (K.whiskerL β Φ) (D.comp₁ ψ φ₁) (D.comp₁ ψ φ₂) :=
  D.hcomp (D.id₂ ψ) Φ'

/-- Displayed right whiskering inside `D`. -/
def whiskerR {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {f g h : K.Obj} {β₁ β₂ : K.Hom g h} {α : K.Hom f g} {Ψ : K.Hom2 β₁ β₂}
    {u : D.Obj f} {v : D.Obj g} {w : D.Obj h}
    {ψ₁ : D.Hom β₁ v w} {ψ₂ : D.Hom β₂ v w} (Ψ' : D.Hom2 Ψ ψ₁ ψ₂)
    (φ : D.Hom α u v) :
    D.Hom2 (K.whiskerR Ψ α) (D.comp₁ ψ₁ φ) (D.comp₁ ψ₂ φ) :=
  D.hcomp Ψ' (D.id₂ φ)

end DisplayedStrict2CatCore

/-- Full **Displayed Strict 2-Category** over `K : Strict2Cat`. -/
structure DisplayedStrict2Cat (K : Strict2Cat) extends DisplayedStrict2CatCore K where
  id_hcomp : ∀ {f g : K.Obj} {α₁ α₂ : K.Hom f g} {Φ : K.Hom2 α₁ α₂}
    {u : Obj f} {v : Obj g} {θ₁ : Hom α₁ u v} {θ₂ : Hom α₂ u v}
    (Φ' : Hom2 Φ θ₁ θ₂),
    HEq (vcomp (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.id_comp₁ α₂) (id_comp₁ θ₂))
          (hcomp (id₂ (id₁ v)) Φ'))
        (vcomp Φ' (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.id_comp₁ α₁) (id_comp₁ θ₁)))
  hcomp_id_right : ∀ {f g : K.Obj} {α₁ α₂ : K.Hom f g} {Φ : K.Hom2 α₁ α₂}
    {u : Obj f} {v : Obj g} {θ₁ : Hom α₁ u v} {θ₂ : Hom α₂ u v}
    (Φ' : Hom2 Φ θ₁ θ₂),
    HEq (vcomp (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.comp₁_id α₂) (comp₁_id θ₂))
          (hcomp Φ' (id₂ (id₁ u))))
        (vcomp Φ' (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.comp₁_id α₁) (comp₁_id θ₁)))
  hcomp_assoc : ∀ {f g h k : K.Obj}
    {γ₁ γ₂ : K.Hom h k} {β₁ β₂ : K.Hom g h} {α₁ α₂ : K.Hom f g}
    {Θ : K.Hom2 γ₁ γ₂} {Ψ : K.Hom2 β₁ β₂} {Φ : K.Hom2 α₁ α₂}
    {u : Obj f} {v : Obj g} {w : Obj h} {x : Obj k}
    {γ₁' : Hom γ₁ w x} {γ₂' : Hom γ₂ w x}
    {β₁' : Hom β₁ v w} {β₂' : Hom β₂ v w}
    {α₁' : Hom α₁ u v} {α₂' : Hom α₂ u v}
    (Θ' : Hom2 Θ γ₁' γ₂') (Ψ' : Hom2 Ψ β₁' β₂') (Φ' : Hom2 Φ α₁' α₂'),
    HEq (vcomp (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.assoc₁ γ₂ β₂ α₂) (assoc₁ γ₂' β₂' α₂'))
          (hcomp (hcomp Θ' Ψ') Φ'))
        (vcomp (hcomp Θ' (hcomp Ψ' Φ'))
          (toDisplayedStrict2CatCore.dispEqToHom₂ (h := K.assoc₁ γ₁ β₁ α₁) (assoc₁ γ₁' β₁' α₁')))

/-- Helper: `Sigma.ext` for dependent pairs (100% constructive, zero axioms). -/
theorem sigma_ext {α : Type u} {β : α → Type v} {x y : Σ a, β a}
    (h₁ : x.1 = y.1) (h₂ : HEq x.2 y.2) : x = y := by
  cases x; cases y
  simp only at h₁ h₂
  subst h₁
  have h₂' := eq_of_heq h₂
  subst h₂'
  rfl

/-- Total `Strict2Cat` (Grothendieck construction) of a `DisplayedStrict2Cat`. -/
abbrev DisplayedStrict2Cat.totalCore {K : Strict2Cat} (D : DisplayedStrict2CatCore K) :
    Strict2CatCore where
  Obj := Σ f : K.Obj, D.Obj f
  Hom x y := Σ α : K.Hom x.1 y.1, D.Hom α x.2 y.2
  Hom2 p q := Σ Φ : K.Hom2 p.1 q.1, D.Hom2 Φ p.2 q.2
  id₁ x := ⟨K.id₁ x.1, D.id₁ x.2⟩
  comp₁ q p := ⟨K.comp₁ q.1 p.1, D.comp₁ q.2 p.2⟩
  id_comp₁ p := sigma_ext (K.id_comp₁ p.1) (D.id_comp₁ p.2)
  comp₁_id p := sigma_ext (K.comp₁_id p.1) (D.comp₁_id p.2)
  assoc₁ r q p := sigma_ext (K.assoc₁ r.1 q.1 p.1) (D.assoc₁ r.2 q.2 p.2)
  id₂ p := ⟨K.id₂ p.1, D.id₂ p.2⟩
  vcomp Ψ Φ := ⟨K.vcomp Ψ.1 Φ.1, D.vcomp Ψ.2 Φ.2⟩
  id_vcomp Φ := sigma_ext (K.id_vcomp Φ.1) (D.id_vcomp Φ.2)
  vcomp_id Φ := sigma_ext (K.vcomp_id Φ.1) (D.vcomp_id Φ.2)
  vcomp_assoc Θ Ψ Φ := sigma_ext (K.vcomp_assoc Θ.1 Ψ.1 Φ.1) (D.vcomp_assoc Θ.2 Ψ.2 Φ.2)
  hcomp Ψ Φ := ⟨K.hcomp Ψ.1 Φ.1, D.hcomp Ψ.2 Φ.2⟩
  hcomp_id q p := sigma_ext (K.hcomp_id q.1 p.1) (D.hcomp_id q.2 p.2)
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ :=
    sigma_ext (K.interchange Ψ₂.1 Ψ₁.1 Φ₂.1 Φ₁.1) (D.interchange Ψ₂.2 Ψ₁.2 Φ₂.2 Φ₁.2)

theorem DisplayedStrict2Cat.totalCore_eqToHom₁ {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {x y : (DisplayedStrict2Cat.totalCore D).Obj} (h : x = y) :
    (DisplayedStrict2Cat.totalCore D).eqToHom₁ h =
      ⟨K.eqToHom₁ (congrArg Sigma.fst h), D.dispEqToHom₁ (by cases h; exact HEq.rfl)⟩ := by
  cases h; rfl

theorem DisplayedStrict2Cat.totalCore_eqToHom₂ {K : Strict2Cat} (D : DisplayedStrict2CatCore K)
    {x y : (DisplayedStrict2Cat.totalCore D).Obj}
    {p q : (DisplayedStrict2Cat.totalCore D).Hom x y} (h : p = q) :
    (DisplayedStrict2Cat.totalCore D).eqToHom₂ h =
      ⟨K.eqToHom₂ (congrArg Sigma.fst h), D.dispEqToHom₂ (by cases h; exact HEq.rfl)⟩ := by
  cases h; rfl

/-- Total `Strict2Cat` of a full `DisplayedStrict2Cat`. -/
abbrev DisplayedStrict2Cat.total {K : Strict2Cat} (D : DisplayedStrict2Cat K) : Strict2Cat where
  toStrict2CatCore := DisplayedStrict2Cat.totalCore D.toDisplayedStrict2CatCore
  id_hcomp Φ := by
    rw [DisplayedStrict2Cat.totalCore_eqToHom₂, DisplayedStrict2Cat.totalCore_eqToHom₂]
    exact sigma_ext (K.id_hcomp Φ.1) (D.id_hcomp Φ.2)
  hcomp_id_right Φ := by
    rw [DisplayedStrict2Cat.totalCore_eqToHom₂, DisplayedStrict2Cat.totalCore_eqToHom₂]
    exact sigma_ext (K.hcomp_id_right Φ.1) (D.hcomp_id_right Φ.2)
  hcomp_assoc Θ Ψ Φ := by
    rw [DisplayedStrict2Cat.totalCore_eqToHom₂, DisplayedStrict2Cat.totalCore_eqToHom₂]
    exact sigma_ext (K.hcomp_assoc Θ.1 Ψ.1 Φ.1) (D.hcomp_assoc Θ.2 Ψ.2 Φ.2)

/-- Constant (weakened) `DisplayedStrict2CatCore` over `K` with fiber `L`. -/
abbrev DisplayedStrict2Cat.constCore (K L : Strict2Cat) : DisplayedStrict2CatCore K where
  Obj _ := L.Obj
  Hom _ u v := L.Hom u v
  Hom2 := fun {_ _ _ _} _ {_ _} θ ψ => L.Hom2 θ ψ
  id₁ u := L.id₁ u
  comp₁ q p := L.comp₁ q p
  id_comp₁ θ := heq_of_eq (L.id_comp₁ θ)
  comp₁_id θ := heq_of_eq (L.comp₁_id θ)
  assoc₁ γ β α := heq_of_eq (L.assoc₁ γ β α)
  id₂ θ := L.id₂ θ
  vcomp Ψ Φ := L.vcomp Ψ Φ
  id_vcomp Ξ := heq_of_eq (L.id_vcomp Ξ)
  vcomp_id Ξ := heq_of_eq (L.vcomp_id Ξ)
  vcomp_assoc Θ Ψ Φ := heq_of_eq (L.vcomp_assoc Θ Ψ Φ)
  hcomp Ψ Φ := L.hcomp Ψ Φ
  hcomp_id ψ φ := heq_of_eq (L.hcomp_id ψ φ)
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := heq_of_eq (L.interchange Ψ₂ Ψ₁ Φ₂ Φ₁)

private theorem constCore_dispEqToHom₂ (K L : Strict2Cat)
    {f g : K.Obj} {α β : K.Hom f g} (h : α = β)
    {u v : L.Obj} {θ ψ : L.Hom u v} (hθ : HEq θ ψ) :
    (DisplayedStrict2Cat.constCore K L).dispEqToHom₂ (h := h) hθ =
      L.eqToHom₂ (eq_of_heq hθ) := by
  cases h
  have hθ' := eq_of_heq hθ
  cases hθ'
  rfl

/-- Constant (weakened) `DisplayedStrict2Cat` over `K` with fiber `L`. -/
abbrev DisplayedStrict2Cat.const (K L : Strict2Cat) : DisplayedStrict2Cat K where
  toDisplayedStrict2CatCore := DisplayedStrict2Cat.constCore K L
  id_hcomp Φ := by
    rw [constCore_dispEqToHom₂, constCore_dispEqToHom₂]
    exact heq_of_eq (L.id_hcomp Φ)
  hcomp_id_right Φ := by
    rw [constCore_dispEqToHom₂, constCore_dispEqToHom₂]
    exact heq_of_eq (L.hcomp_id_right Φ)
  hcomp_assoc Θ Ψ Φ := by
    rw [constCore_dispEqToHom₂, constCore_dispEqToHom₂]
    exact heq_of_eq (L.hcomp_assoc Θ Ψ Φ)

/-! ## 3. Displayed Gray-Categories (`GrayDisplay`), Context Extension & Σ-Types -/

/-- A **Dependent Type** `Γ ⊢ A type` in our display-map / pseudo-CwF model:
a Grothendieck total `GrayCategory` `total` (which is automatically a full weak
`GPSTricategory` via `GrayCategory.toGPSTricategory`) equipped with a strict
display projection `proj : total → Γ`. -/
structure GrayDisplay (Γ : GrayCategory) where
  total : GrayCategory
  proj : StrictGrayFunctor total Γ

/-- Context extension `Γ.A := A.total` (a genuine `GrayCategory`). -/
abbrev TotalGray (Γ : GrayCategory) (A : GrayDisplay Γ) : GrayCategory :=
  A.total

/-- **Theorem (Context Extension is a Full Weak GPS Tricategory):**
For every context `Γ : GrayCategory` and dependent type `A : GrayDisplay Γ`,
the extended context `Γ.A = TotalGray Γ A` is a full weak `GPSTricategory`. -/
abbrev TotalGray.toGPSTricategory (Γ : GrayCategory) (A : GrayDisplay Γ) :
    GPSTricategory :=
  A.total.toGPSTricategory

/-- Fiber 0-cells of `A` lying strictly over `a : Γ.Obj`. -/
abbrev GrayDisplay.Fiber₀ {Γ : GrayCategory} (A : GrayDisplay Γ) (a : Γ.Obj) : Type :=
  { x : A.total.Obj // A.proj.map₀ x = a }

/-- Dependent 1-cells of `A` lying over `f : Γ.Hom₁ a b` (up to `eqToHom`). -/
structure GrayDisplay.Fiber₁ {Γ : GrayCategory} (A : GrayDisplay Γ)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b) where
  hom₁ : A.total.Hom₁ x.1 y.1
  over : HEq (A.proj.map₁ hom₁) f

/-- A **Dependent Term** `Γ ⊢ t : A` is a strict Gray-section of `A.proj : Γ.A → Γ`. -/
structure GraySection (Γ : GrayCategory) (A : GrayDisplay Γ) where
  toFunctor : StrictGrayFunctor Γ A.total
  section_law : StrictGrayFunctor.comp A.proj toFunctor = StrictGrayFunctor.id Γ

namespace GraySection

/-- Evaluate a dependent term `Γ ⊢ t : A` at a 0-cell `a : Γ.Obj` in `A.Fiber₀ a`. -/
def eval₀ {Γ : GrayCategory} {A : GrayDisplay Γ} (t : GraySection Γ A)
    (a : Γ.Obj) : A.Fiber₀ a :=
  ⟨t.toFunctor.map₀ a, congrArg (fun F => F.map₀ a) t.section_law⟩

theorem ext {Γ : GrayCategory} {A : GrayDisplay Γ} {t₁ t₂ : GraySection Γ A}
    (h : t₁.toFunctor = t₂.toFunctor) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at h; subst h; rfl

end GraySection

/-! ## 4. Product Gray-Categories & Weakening (`Γ ⊢ B`) -/

private theorem const_total_eqToHom₁_fst (K L : Strict2Cat)
    {x y : (DisplayedStrict2Cat.const K L).total.Obj} (h : x = y) :
    ((DisplayedStrict2Cat.const K L).total.eqToHom₁ h).1 = K.eqToHom₁ (congrArg Sigma.fst h) := by
  cases h; rfl

private theorem const_total_eqToHom₁_snd (K L : Strict2Cat)
    {x y : (DisplayedStrict2Cat.const K L).total.Obj} (h : x = y) :
    ((DisplayedStrict2Cat.const K L).total.eqToHom₁ h).2 = L.eqToHom₁ (congrArg Sigma.snd h) := by
  cases h; rfl

private theorem const_total_eqToHom₂_fst (K L : Strict2Cat)
    {x y : (DisplayedStrict2Cat.const K L).total.Obj}
    {p q : (DisplayedStrict2Cat.const K L).total.Hom x y} (h : p = q) :
    ((DisplayedStrict2Cat.const K L).total.eqToHom₂ h).1 = K.eqToHom₂ (congrArg Sigma.fst h) := by
  cases h; rfl

private theorem const_total_eqToHom₂_snd (K L : Strict2Cat)
    {x y : (DisplayedStrict2Cat.const K L).total.Obj}
    {p q : (DisplayedStrict2Cat.const K L).total.Hom x y} (h : p = q) :
    ((DisplayedStrict2Cat.const K L).total.eqToHom₂ h).2 = L.eqToHom₂ (congrArg Sigma.snd h) := by
  cases h; rfl

private theorem const_total_whiskerL_fst (K L : Strict2Cat)
    {x y z : (DisplayedStrict2Cat.const K L).total.Obj}
    (β : (DisplayedStrict2Cat.const K L).total.Hom y z)
    {α₁ α₂ : (DisplayedStrict2Cat.const K L).total.Hom x y}
    (Φ : (DisplayedStrict2Cat.const K L).total.Hom2 α₁ α₂) :
    ((DisplayedStrict2Cat.const K L).total.whiskerL β Φ).1 = K.whiskerL β.1 Φ.1 := rfl

private theorem const_total_whiskerL_snd (K L : Strict2Cat)
    {x y z : (DisplayedStrict2Cat.const K L).total.Obj}
    (β : (DisplayedStrict2Cat.const K L).total.Hom y z)
    {α₁ α₂ : (DisplayedStrict2Cat.const K L).total.Hom x y}
    (Φ : (DisplayedStrict2Cat.const K L).total.Hom2 α₁ α₂) :
    ((DisplayedStrict2Cat.const K L).total.whiskerL β Φ).2 = L.whiskerL β.2 Φ.2 := rfl

private theorem const_total_whiskerR_fst (K L : Strict2Cat)
    {x y z : (DisplayedStrict2Cat.const K L).total.Obj}
    {β₁ β₂ : (DisplayedStrict2Cat.const K L).total.Hom y z}
    (Ψ : (DisplayedStrict2Cat.const K L).total.Hom2 β₁ β₂)
    (α : (DisplayedStrict2Cat.const K L).total.Hom x y) :
    ((DisplayedStrict2Cat.const K L).total.whiskerR Ψ α).1 = K.whiskerR Ψ.1 α.1 := rfl

private theorem const_total_whiskerR_snd (K L : Strict2Cat)
    {x y z : (DisplayedStrict2Cat.const K L).total.Obj}
    {β₁ β₂ : (DisplayedStrict2Cat.const K L).total.Hom y z}
    (Ψ : (DisplayedStrict2Cat.const K L).total.Hom2 β₁ β₂)
    (α : (DisplayedStrict2Cat.const K L).total.Hom x y) :
    ((DisplayedStrict2Cat.const K L).total.whiskerR Ψ α).2 = L.whiskerR Ψ.2 α.2 := rfl

private theorem nat_square_congr (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {q₁ q₂ : K.Hom x₂ y₂} {p₁ p₂ : K.Hom x₁ y₁}
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {Ψ : K.Hom2 B₁ B₂}
    {h1 : K.comp₁ q₁ A₁ = K.comp₁ B₁ p₁} {h2 : K.comp₁ q₁ A₂ = K.comp₁ B₂ p₁}
    {h1' : K.comp₁ q₂ A₁ = K.comp₁ B₁ p₂} {h2' : K.comp₁ q₂ A₂ = K.comp₁ B₂ p₂}
    (h : K.vcomp (K.eqToHom₂ h2') (K.whiskerL q₂ Φ) = K.vcomp (K.whiskerR Ψ p₂) (K.eqToHom₂ h1')) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL q₁ Φ) = K.vcomp (K.whiskerR Ψ p₁) (K.eqToHom₂ h1) := by
  cases hq; cases hp; exact h

/-- The **Product Gray-Category** `G × H` (strict Cartesian product in `Gray`). -/
abbrev GrayCategory.prodCore (G H : GrayCategory) : GrayCore where
  Obj := Σ _ : G.Obj, H.Obj
  hom x y := (DisplayedStrict2Cat.const (G.hom x.1 y.1) (H.hom x.2 y.2)).total
  id₁ x := ⟨G.id₁ x.1, H.id₁ x.2⟩
  comp₁ q p := ⟨G.comp₁ q.1 p.1, H.comp₁ q.2 p.2⟩
  id_comp₁ p := sigma_ext (G.id_comp₁ p.1) (heq_of_eq (H.id_comp₁ p.2))
  comp₁_id p := sigma_ext (G.comp₁_id p.1) (heq_of_eq (H.comp₁_id p.2))
  assoc₁ r q p := sigma_ext (G.assoc₁ r.1 q.1 p.1) (heq_of_eq (H.assoc₁ r.2 q.2 p.2))
  whiskerL₂ {_ _ _} q {_ _} α := ⟨G.whiskerL₂ q.1 α.1, H.whiskerL₂ q.2 α.2⟩
  whiskerR₂ {_ _ _ _ _} β p := ⟨G.whiskerR₂ β.1 p.1, H.whiskerR₂ β.2 p.2⟩
  whiskerL₃ {_ _ _} q {_ _ _ _} Φ := ⟨G.whiskerL₃ q.1 Φ.1, H.whiskerL₃ q.2 Φ.2⟩
  whiskerR₃ {_ _ _ _ _ _ _} Ψ p := ⟨G.whiskerR₃ Ψ.1 p.1, H.whiskerR₃ Ψ.2 p.2⟩
  whiskerL₂_id {_ _ _} q p := sigma_ext (G.whiskerL₂_id q.1 p.1) (heq_of_eq (H.whiskerL₂_id q.2 p.2))
  whiskerL₂_comp {_ _ _} q {_ _ _} α₂ α₁ :=
    sigma_ext (G.whiskerL₂_comp q.1 α₂.1 α₁.1) (heq_of_eq (H.whiskerL₂_comp q.2 α₂.2 α₁.2))
  whiskerL₃_id {_ _ _} q {_ _} α := sigma_ext (G.whiskerL₃_id q.1 α.1) (heq_of_eq (H.whiskerL₃_id q.2 α.2))
  whiskerL₃_vcomp {_ _ _} q {_ _ _ _ _} Φ₂ Φ₁ :=
    sigma_ext (G.whiskerL₃_vcomp q.1 Φ₂.1 Φ₁.1) (heq_of_eq (H.whiskerL₃_vcomp q.2 Φ₂.2 Φ₁.2))
  whiskerL₃_hcomp {_ _ _} q {_ _ _ _ _ _ _} Ψ Φ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_fst]; exact G.whiskerL₃_hcomp q.1 Ψ.1 Φ.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_snd]; exact H.whiskerL₃_hcomp q.2 Ψ.2 Φ.2
  whiskerR₂_id {_ _ _} q p := sigma_ext (G.whiskerR₂_id q.1 p.1) (heq_of_eq (H.whiskerR₂_id q.2 p.2))
  whiskerR₂_comp {_ _ _ _ _ _} β₂ β₁ p :=
    sigma_ext (G.whiskerR₂_comp β₂.1 β₁.1 p.1) (heq_of_eq (H.whiskerR₂_comp β₂.2 β₁.2 p.2))
  whiskerR₃_id {_ _ _ _ _} β p := sigma_ext (G.whiskerR₃_id β.1 p.1) (heq_of_eq (H.whiskerR₃_id β.2 p.2))
  whiskerR₃_vcomp {_ _ _ _ _ _ _ _} Ψ₂ Ψ₁ p :=
    sigma_ext (G.whiskerR₃_vcomp Ψ₂.1 Ψ₁.1 p.1) (heq_of_eq (H.whiskerR₃_vcomp Ψ₂.2 Ψ₁.2 p.2))
  whiskerR₃_hcomp {_ _ _ _ _ _ _ _ _ _} Ψ Φ p := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_fst]; exact G.whiskerR₃_hcomp Ψ.1 Φ.1 p.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_snd]; exact H.whiskerR₃_hcomp Ψ.2 Φ.2 p.2
  id_whiskerL₂ {_ _ _ _} α := by
    apply sigma_ext
    · change (G.hom _ _).comp₁ _ _ = (G.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_fst]; exact G.id_whiskerL₂ α.1
    · apply heq_of_eq; change (H.hom _ _).comp₁ _ _ = (H.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_snd]; exact H.id_whiskerL₂ α.2
  whiskerR_id₂ {_ _ _ _} β := by
    apply sigma_ext
    · change (G.hom _ _).comp₁ _ _ = (G.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_fst]; exact G.whiskerR_id₂ β.1
    · apply heq_of_eq; change (H.hom _ _).comp₁ _ _ = (H.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_snd]; exact H.whiskerR_id₂ β.2
  comp_whiskerL₂ {_ _ _ _} h g {_ _} α := by
    apply sigma_ext
    · change (G.hom _ _).comp₁ _ _ = (G.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_fst]; exact G.comp_whiskerL₂ h.1 g.1 α.1
    · apply heq_of_eq; change (H.hom _ _).comp₁ _ _ = (H.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_snd]; exact H.comp_whiskerL₂ h.2 g.2 α.2
  whiskerR_comp₂ {_ _ _ _ _ _} γ g f := by
    apply sigma_ext
    · change (G.hom _ _).comp₁ _ _ = (G.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_fst]; exact G.whiskerR_comp₂ γ.1 g.1 f.1
    · apply heq_of_eq; change (H.hom _ _).comp₁ _ _ = (H.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_snd]; exact H.whiskerR_comp₂ γ.2 g.2 f.2
  whisker_mid₂ {_ _ _ _} h {_ _} β f := by
    apply sigma_ext
    · change (G.hom _ _).comp₁ _ _ = (G.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_fst]; exact G.whisker_mid₂ h.1 β.1 f.1
    · apply heq_of_eq; change (H.hom _ _).comp₁ _ _ = (H.hom _ _).comp₁ _ _
      simp only [const_total_eqToHom₁_snd]; exact H.whisker_mid₂ h.2 β.2 f.2
  id_whiskerL₃ {_ _ _ _ _ _} Φ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact const_total_eqToHom₁_fst _ _ _
      · exact const_total_eqToHom₁_fst _ _ _
      · exact G.id_whiskerL₃ Φ.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact const_total_eqToHom₁_snd _ _ _
      · exact const_total_eqToHom₁_snd _ _ _
      · exact H.id_whiskerL₃ Φ.2
  whiskerR_id₃ {_ _ _ _ _ _} Ψ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact const_total_eqToHom₁_fst _ _ _
      · exact const_total_eqToHom₁_fst _ _ _
      · exact G.whiskerR_id₃ Ψ.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact const_total_eqToHom₁_snd _ _ _
      · exact const_total_eqToHom₁_snd _ _ _
      · exact H.whiskerR_id₃ Ψ.2
  comp_whiskerL₃ {_ _ _ _} h g {_ _ _ _} Φ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact const_total_eqToHom₁_fst _ _ _
      · exact const_total_eqToHom₁_fst _ _ _
      · exact G.comp_whiskerL₃ h.1 g.1 Φ.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact const_total_eqToHom₁_snd _ _ _
      · exact const_total_eqToHom₁_snd _ _ _
      · exact H.comp_whiskerL₃ h.2 g.2 Φ.2
  whiskerR_comp₃ {_ _ _ _ _ _ _ _} Θ g f := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact const_total_eqToHom₁_fst _ _ _
      · exact const_total_eqToHom₁_fst _ _ _
      · exact G.whiskerR_comp₃ Θ.1 g.1 f.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact const_total_eqToHom₁_snd _ _ _
      · exact const_total_eqToHom₁_snd _ _ _
      · exact H.whiskerR_comp₃ Θ.2 g.2 f.2
  whisker_mid₃ {_ _ _ _} h {_ _ _ _} Ψ f := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact const_total_eqToHom₁_fst _ _ _
      · exact const_total_eqToHom₁_fst _ _ _
      · exact G.whisker_mid₃ h.1 Ψ.1 f.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact const_total_eqToHom₁_snd _ _ _
      · exact const_total_eqToHom₁_snd _ _ _
      · exact H.whisker_mid₃ h.2 Ψ.2 f.2

private theorem prodCore_eqToHom₂_fst (G H : GrayCategory)
    {a b : (G.prodCore H).Obj} {f g : (G.prodCore H).Hom₁ a b} (h : f = g) :
    ((G.prodCore H).eqToHom₂ h).1 = G.eqToHom₂ (congrArg Sigma.fst h) := by
  cases h; rfl

private theorem prodCore_eqToHom₂_snd (G H : GrayCategory)
    {a b : (G.prodCore H).Obj} {f g : (G.prodCore H).Hom₁ a b} (h : f = g) :
    ((G.prodCore H).eqToHom₂ h).2 = H.eqToHom₂ (congrArg Sigma.snd h) := by
  cases h; rfl

/-- The full **Product Gray-Category** `G × H`. -/
abbrev GrayCategory.prod (G H : GrayCategory) : GrayCategory where
  toGrayCore := GrayCategory.prodCore G H
  inter β α := ⟨G.inter β.1 α.1, H.inter β.2 α.2⟩
  interInv β α := ⟨G.interInv β.1 α.1, H.interInv β.2 α.2⟩
  inter_inv_comp β α :=
    sigma_ext (G.inter_inv_comp β.1 α.1) (heq_of_eq (H.inter_inv_comp β.2 α.2))
  inter_comp_inv β α :=
    sigma_ext (G.inter_comp_inv β.1 α.1) (heq_of_eq (H.inter_comp_inv β.2 α.2))
  inter_natural Ψ Φ :=
    sigma_ext (G.inter_natural Ψ.1 Φ.1) (heq_of_eq (H.inter_natural Ψ.2 Φ.2))
  inter_id_left {_ _ _} g {_ _} α := by
    apply sigma_ext
    · simp only [const_total_eqToHom₂_fst]; exact G.inter_id_left g.1 α.1
    · apply heq_of_eq; simp only [const_total_eqToHom₂_snd]; exact H.inter_id_left g.2 α.2
  inter_id_right {_ _ _ _ _} β f := by
    apply sigma_ext
    · simp only [const_total_eqToHom₂_fst]; exact G.inter_id_right β.1 f.1
    · apply heq_of_eq; simp only [const_total_eqToHom₂_snd]; exact H.inter_id_right β.2 f.2
  inter_comp_left {_ _ _ _ _ _ _ _} β₂ β₁ α := by
    apply sigma_ext
    · simp only [const_total_whiskerL_fst, const_total_whiskerR_fst,
                 const_total_eqToHom₂_fst]
      exact G.inter_comp_left β₂.1 β₁.1 α.1
    · apply heq_of_eq
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd,
                 const_total_eqToHom₂_snd]
      exact H.inter_comp_left β₂.2 β₁.2 α.2
  inter_comp_right {_ _ _ _ _ _ _ _} β α₂ α₁ := by
    apply sigma_ext
    · simp only [const_total_whiskerL_fst, const_total_whiskerR_fst,
                 const_total_eqToHom₂_fst]
      exact G.inter_comp_right β.1 α₂.1 α₁.1
    · apply heq_of_eq
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd,
                 const_total_eqToHom₂_snd]
      exact H.inter_comp_right β.2 α₂.2 α₁.2
  inter_whiskerL {_ _ _ _} h {_ _ _ _} β α := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact G.inter_whiskerL h.1 β.1 α.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact H.inter_whiskerL h.2 β.2 α.2
  inter_whiskerR {_ _ _ _ _ _ _ _} β α e := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact G.inter_whiskerR β.1 α.1 e.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact H.inter_whiskerR β.2 α.2 e.2
  inter_whiskerMid {_ _ _ _ _ _} γ g {_ _} α := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact G.inter_whiskerMid γ.1 g.1 α.1
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact H.inter_whiskerMid γ.2 g.2 α.2

/-- First projection `G × H → G`. -/
def GrayCategory.prodFst (G H : GrayCategory) :
    StrictGrayFunctor (GrayCategory.prod G H) G where
  map₀ x := x.1
  map₁ f := f.1
  map₂ α := α.1
  map₃ Φ := Φ.1
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := rfl
  map_whiskerL₂ {_ _ _} _ {_ _} α := by
    simp only [GrayCore.eqToHom₂_refl, (G.hom _ _).id_comp₁, (G.hom _ _).comp₁_id]
  map_whiskerR₂ {_ _ _ _ _} β _ := by
    simp only [GrayCore.eqToHom₂_refl, (G.hom _ _).id_comp₁, (G.hom _ _).comp₁_id]
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (G.hom _ _) (G.inter β.1 α.1) hsrc htgt
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} _ _ := by
    simp only [Strict2CatCore.eqToHom₂_refl, (G.hom _ _).id_vcomp, (G.hom _ _).vcomp_id]
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (G.hom _ _) (G.whiskerL₃ g.1 Φ.1) _ _
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (G.hom _ _) (G.whiskerR₃ Ψ.1 f.1) _ _

/-- Second projection `G × H → H`. -/
def GrayCategory.prodSnd (G H : GrayCategory) :
    StrictGrayFunctor (GrayCategory.prod G H) H where
  map₀ x := x.2
  map₁ f := f.2
  map₂ α := α.2
  map₃ Φ := Φ.2
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := rfl
  map_whiskerL₂ {_ _ _} _ {_ _} α := by
    simp only [GrayCore.eqToHom₂_refl, (H.hom _ _).id_comp₁, (H.hom _ _).comp₁_id]
  map_whiskerR₂ {_ _ _ _ _} β _ := by
    simp only [GrayCore.eqToHom₂_refl, (H.hom _ _).id_comp₁, (H.hom _ _).comp₁_id]
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (H.hom _ _) (H.inter β.2 α.2) hsrc htgt
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} _ _ := by
    simp only [Strict2CatCore.eqToHom₂_refl, (H.hom _ _).id_vcomp, (H.hom _ _).vcomp_id]
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (H.hom _ _) (H.whiskerL₃ g.2 Φ.2) _ _
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f :=
    StrictGrayFunctor.id_whiskerL_eq_whiskerR (H.hom _ _) (H.whiskerR₃ Ψ.2 f.2) _ _

private theorem prod_eqToHom₂ (G H : GrayCategory)
    {a b : (G.prod H).Obj} {f g : (G.prod H).Hom₁ a b} (h : f = g) :
    (G.prod H).eqToHom₂ h =
      ⟨G.eqToHom₂ (congrArg Sigma.fst h), H.eqToHom₂ (congrArg Sigma.snd h)⟩ := by
  cases h; rfl

private theorem prod_eqToHom₃ (G H : GrayCategory)
    {a b : (G.prod H).Obj} {f g : (G.prod H).Hom₁ a b}
    {α β : (G.prod H).Hom₂ f g} (h : α = β) :
    ((G.prod H).hom a b).eqToHom₂ h =
      ⟨(G.hom a.1 b.1).eqToHom₂ (congrArg Sigma.fst h),
       (H.hom a.2 b.2).eqToHom₂ (congrArg Sigma.snd h)⟩ := by
  cases h; rfl

/-- Pairing of strict Gray-functors `⟨F, K⟩ : Γ → G × H`. -/
def GrayCategory.prodPair {Γ G H : GrayCategory}
    (F : StrictGrayFunctor Γ G) (K : StrictGrayFunctor Γ H) :
    StrictGrayFunctor Γ (GrayCategory.prod G H) where
  map₀ a := ⟨F.map₀ a, K.map₀ a⟩
  map₁ f := ⟨F.map₁ f, K.map₁ f⟩
  map₂ α := ⟨F.map₂ α, K.map₂ α⟩
  map₃ Φ := ⟨F.map₃ Φ, K.map₃ Φ⟩
  map_id₁ a := sigma_ext (F.map_id₁ a) (heq_of_eq (K.map_id₁ a))
  map_comp₁ g f := sigma_ext (F.map_comp₁ g f) (heq_of_eq (K.map_comp₁ g f))
  map_id₂ f := sigma_ext (F.map_id₂ f) (heq_of_eq (K.map_id₂ f))
  map_vcomp₂ α₂ α₁ := sigma_ext (F.map_vcomp₂ α₂ α₁) (heq_of_eq (K.map_vcomp₂ α₂ α₁))
  map_id₃ α := sigma_ext (F.map_id₃ α) (heq_of_eq (K.map_id₃ α))
  map_vcomp₃ Φ₂ Φ₁ := sigma_ext (F.map_vcomp₃ Φ₂ Φ₁) (heq_of_eq (K.map_vcomp₃ Φ₂ Φ₁))
  map_whiskerL₂ {_ _ _} g {_ _} α := by
    rw [prod_eqToHom₂, prod_eqToHom₂]
    exact sigma_ext (F.map_whiskerL₂ g α) (heq_of_eq (K.map_whiskerL₂ g α))
  map_whiskerR₂ {_ _ _ _ _} β f := by
    rw [prod_eqToHom₂, prod_eqToHom₂]
    exact sigma_ext (F.map_whiskerR₂ β f) (heq_of_eq (K.map_whiskerR₂ β f))
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact F.map_inter β α (F.toGrayFunctor.map_interSrc β α) (F.toGrayFunctor.map_interTgt β α)
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact K.map_inter β α (K.toGrayFunctor.map_interSrc β α) (K.toGrayFunctor.map_interTgt β α)
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_fst]; exact F.map_hcomp₃ Ψ Φ
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_eqToHom₂_snd]; exact K.map_hcomp₃ Ψ Φ
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact F.map_whiskerL₃ g Φ
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact K.map_whiskerL₃ g Φ
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f := by
    apply sigma_ext
    · change (G.hom _ _).vcomp _ _ = (G.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_fst, const_total_whiskerR_fst, const_total_eqToHom₂_fst]
      apply nat_square_congr (G.hom _ _)
      · exact prodCore_eqToHom₂_fst G H _
      · exact prodCore_eqToHom₂_fst G H _
      · exact F.map_whiskerR₃ Ψ f
    · apply heq_of_eq; change (H.hom _ _).vcomp _ _ = (H.hom _ _).vcomp _ _
      simp only [const_total_whiskerL_snd, const_total_whiskerR_snd, const_total_eqToHom₂_snd]
      apply nat_square_congr (H.hom _ _)
      · exact prodCore_eqToHom₂_snd G H _
      · exact prodCore_eqToHom₂_snd G H _
      · exact K.map_whiskerR₃ Ψ f

/-- **Weakening (`Γ ⊢ B type`):** Any closed Gray-category `B` weakens to a
`GrayDisplay Γ` whose total space is `Γ × B` (a full `GPSTricategory`). -/
abbrev GrayDisplay.weaken (Γ B : GrayCategory) : GrayDisplay Γ where
  total := GrayCategory.prod Γ B
  proj := GrayCategory.prodFst Γ B

/-- Lift a closed functor `F : Γ → B` to a section `Γ ⊢ F : weaken Γ B`. -/
def GraySection.ofFunctor {Γ B : GrayCategory} (F : StrictGrayFunctor Γ B) :
    GraySection Γ (GrayDisplay.weaken Γ B) where
  toFunctor := GrayCategory.prodPair (StrictGrayFunctor.id Γ) F
  section_law := rfl

/-- Extract the underlying functor `Γ → B` from a section `Γ ⊢ t : weaken Γ B`. -/
def GraySection.toClosedFunctor {Γ B : GrayCategory}
    (t : GraySection Γ (GrayDisplay.weaken Γ B)) : StrictGrayFunctor Γ B :=
  StrictGrayFunctor.comp (GrayCategory.prodSnd Γ B) t.toFunctor

/-- Exact β-law for weakened terms: `toClosedFunctor (ofFunctor F) = F`. -/
theorem GraySection.weaken_beta {Γ B : GrayCategory} (F : StrictGrayFunctor Γ B) :
    GraySection.toClosedFunctor (GraySection.ofFunctor F) = F := by
  cases F with | mk g _ _ _ => cases g; rfl

/-! ## 4b. CwF Reindexing / Pullback (`GrayDisplay.pullback`) and Term Substitution -/

namespace PullbackGray

private theorem heq_of_eqToHom₁_conj {K : Strict2Cat} {u v u' v' : K.Obj}
    (hu : u = u') (hv : v = v') {x : K.Hom u v} {y : K.Hom u' v'}
    (h : K.comp₁ (K.eqToHom₁ hv) x = K.comp₁ y (K.eqToHom₁ hu)) : HEq x y := by
  cases hu; cases hv
  simp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁, K.id_comp₁, K.comp₁_id] at h
  subst h; exact HEq.rfl

private theorem heq_of_eqToHom₂_conj_id {K : Strict2Cat} {u v : K.Obj}
    {x₁ x₂ y₁ y₂ : K.Hom u v} {Φ : K.Hom2 x₁ x₂} {Ψ : K.Hom2 y₁ y₂}
    (h1 : x₁ = y₁) (h2 : x₂ = y₂)
    (h : K.vcomp (K.eqToHom₂ h2) Φ = K.vcomp Ψ (K.eqToHom₂ h1)) : HEq Φ Ψ := by
  cases h1; cases h2
  simp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂, K.id_vcomp, K.vcomp_id] at h
  subst h; exact HEq.rfl

private theorem heq_of_eqToHom₂_conj {K : Strict2Cat} {u v u' v' : K.Obj}
    (hu : u = u') (hv : v = v')
    {x₁ x₂ : K.Hom u v} {y₁ y₂ : K.Hom u' v'}
    {Φ : K.Hom2 x₁ x₂} {Ψ : K.Hom2 y₁ y₂}
    (h1 : K.comp₁ (K.eqToHom₁ hv) x₁ = K.comp₁ y₁ (K.eqToHom₁ hu))
    (h2 : K.comp₁ (K.eqToHom₁ hv) x₂ = K.comp₁ y₂ (K.eqToHom₁ hu))
    (h : K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.eqToHom₁ hv) Φ) =
         K.vcomp (K.whiskerR Ψ (K.eqToHom₁ hu)) (K.eqToHom₂ h1)) : HEq Φ Ψ := by
  cases hu; cases hv
  dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at h1 h2 h
  have hx1 : x₁ = y₁ := by rw [K.id_comp₁, K.comp₁_id] at h1; exact h1
  have hx2 : x₂ = y₂ := by rw [K.id_comp₁, K.comp₁_id] at h2; exact h2
  cases hx1; cases hx2
  have hL : K.vcomp (K.eqToHom₂ (K.id_comp₁ x₂)) (K.whiskerL (K.id₁ v) Φ) =
            K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ x₁)) := K.id_hcomp Φ
  have hR : K.vcomp (K.eqToHom₂ (K.comp₁_id x₂)) (K.whiskerR Ψ (K.id₁ u)) =
            K.vcomp Ψ (K.eqToHom₂ (K.comp₁_id x₁)) := K.hcomp_id_right Ψ
  have h_eq : Φ = Ψ := by
    have h1' := congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂))) h
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, hL,
        ← K.vcomp_assoc (K.eqToHom₂ (K.comp₁_id x₂)), hR, K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h1'
    have h2' := congrArg (fun z => K.vcomp z (K.eqToHom₂ (K.id_comp₁ x₁).symm)) h1'
    rw [K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_right, K.vcomp_id,
        K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_right, K.vcomp_id] at h2'
    exact h2'
  subst h_eq; exact HEq.rfl

private theorem gray_id₁_heq {G : GrayCategory} {a a' : G.Obj} (ha : a = a') :
    HEq (G.id₁ a) (G.id₁ a') := by cases ha; exact HEq.rfl

private theorem gray_comp₁_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g : G.Hom₁ b c} {f : G.Hom₁ a b} {g' : G.Hom₁ b' c'} {f' : G.Hom₁ a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (G.comp₁ g f) (G.comp₁ g' f') := by
  cases ha; cases hb; cases hc; cases hg; cases hf; exact HEq.rfl

private theorem gray_id₂_heq {G : GrayCategory} {a b a' b' : G.Obj}
    (ha : a = a') (hb : b = b') {f : G.Hom₁ a b} {f' : G.Hom₁ a' b'} (hf : HEq f f') :
    HEq ((G.hom a b).id₁ f) ((G.hom a' b').id₁ f') := by
  cases ha; cases hb; cases hf; exact HEq.rfl

private theorem gray_vcomp₂_heq {G : GrayCategory} {a b a' b' : G.Obj}
    (ha : a = a') (hb : b = b')
    {f g h : G.Hom₁ a b} {f' g' h' : G.Hom₁ a' b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {β : G.Hom₂ g h} {α : G.Hom₂ f g} {β' : G.Hom₂ g' h'} {α' : G.Hom₂ f' g'}
    (hβ : HEq β β') (hα : HEq α α') :
    HEq ((G.hom a b).comp₁ β α) ((G.hom a' b').comp₁ β' α') := by
  cases ha; cases hb; cases hf; cases hg; cases hh; cases hβ; cases hα; exact HEq.rfl

private theorem gray_id₃_heq {G : GrayCategory} {a b a' b' : G.Obj}
    (ha : a = a') (hb : b = b')
    {f g : G.Hom₁ a b} {f' g' : G.Hom₁ a' b'} (hf : HEq f f') (hg : HEq g g')
    {α : G.Hom₂ f g} {α' : G.Hom₂ f' g'} (hα : HEq α α') :
    HEq ((G.hom a b).id₂ α) ((G.hom a' b').id₂ α') := by
  cases ha; cases hb; cases hf; cases hg; cases hα; exact HEq.rfl

private theorem gray_vcomp₃_heq {G : GrayCategory} {a b a' b' : G.Obj}
    (ha : a = a') (hb : b = b')
    {f g : G.Hom₁ a b} {f' g' : G.Hom₁ a' b'} (hf : HEq f f') (hg : HEq g g')
    {α β γ : G.Hom₂ f g} {α' β' γ' : G.Hom₂ f' g'}
    (hα : HEq α α') (hβ : HEq β β') (hγ : HEq γ γ')
    {Ψ : G.Hom₃ β γ} {Φ : G.Hom₃ α β} {Ψ' : G.Hom₃ β' γ'} {Φ' : G.Hom₃ α' β'}
    (hΨ : HEq Ψ Ψ') (hΦ : HEq Φ Φ') :
    HEq ((G.hom a b).vcomp Ψ Φ) ((G.hom a' b').vcomp Ψ' Φ') := by
  cases ha; cases hb; cases hf; cases hg; cases hα; cases hβ; cases hγ; cases hΨ; cases hΦ; exact HEq.rfl

private theorem gray_hcomp₃_heq {G : GrayCategory} {a b a' b' : G.Obj}
    (ha : a = a') (hb : b = b')
    {f g h : G.Hom₁ a b} {f' g' h' : G.Hom₁ a' b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {β₁ β₂ : G.Hom₂ g h} {α₁ α₂ : G.Hom₂ f g}
    {β₁' β₂' : G.Hom₂ g' h'} {α₁' α₂' : G.Hom₂ f' g'}
    (hβ₁ : HEq β₁ β₁') (hβ₂ : HEq β₂ β₂') (hα₁ : HEq α₁ α₁') (hα₂ : HEq α₂ α₂')
    {Ψ : G.Hom₃ β₁ β₂} {Φ : G.Hom₃ α₁ α₂} {Ψ' : G.Hom₃ β₁' β₂'} {Φ' : G.Hom₃ α₁' α₂'}
    (hΨ : HEq Ψ Ψ') (hΦ : HEq Φ Φ') :
    HEq ((G.hom a b).hcomp Ψ Φ) ((G.hom a' b').hcomp Ψ' Φ') := by
  cases ha; cases hb; cases hf; cases hg; cases hh
  cases hβ₁; cases hβ₂; cases hα₁; cases hα₂; cases hΨ; cases hΦ; exact HEq.rfl

private theorem gray_whiskerL₂_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g : G.Hom₁ b c} {g' : G.Hom₁ b' c'} (hg : HEq g g')
    {f₁ f₂ : G.Hom₁ a b} {f₁' f₂' : G.Hom₁ a' b'} (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂')
    {α : G.Hom₂ f₁ f₂} {α' : G.Hom₂ f₁' f₂'} (hα : HEq α α') :
    HEq (G.whiskerL₂ g α) (G.whiskerL₂ g' α') := by
  cases ha; cases hb; cases hc; cases hg; cases hf₁; cases hf₂; cases hα; exact HEq.rfl

private theorem gray_whiskerR₂_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g₁ g₂ : G.Hom₁ b c} {g₁' g₂' : G.Hom₁ b' c'} (hg₁ : HEq g₁ g₁') (hg₂ : HEq g₂ g₂')
    {β : G.Hom₂ g₁ g₂} {β' : G.Hom₂ g₁' g₂'} (hβ : HEq β β')
    {f : G.Hom₁ a b} {f' : G.Hom₁ a' b'} (hf : HEq f f') :
    HEq (G.whiskerR₂ β f) (G.whiskerR₂ β' f') := by
  cases ha; cases hb; cases hc; cases hg₁; cases hg₂; cases hβ; cases hf; exact HEq.rfl

private theorem gray_whiskerL₃_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g : G.Hom₁ b c} {g' : G.Hom₁ b' c'} (hg : HEq g g')
    {f₁ f₂ : G.Hom₁ a b} {f₁' f₂' : G.Hom₁ a' b'} (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂')
    {α₁ α₂ : G.Hom₂ f₁ f₂} {α₁' α₂' : G.Hom₂ f₁' f₂'} (hα₁ : HEq α₁ α₁') (hα₂ : HEq α₂ α₂')
    {Φ : G.Hom₃ α₁ α₂} {Φ' : G.Hom₃ α₁' α₂'} (hΦ : HEq Φ Φ') :
    HEq (G.whiskerL₃ g Φ) (G.whiskerL₃ g' Φ') := by
  cases ha; cases hb; cases hc; cases hg; cases hf₁; cases hf₂; cases hα₁; cases hα₂; cases hΦ; exact HEq.rfl

private theorem gray_whiskerR₃_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g₁ g₂ : G.Hom₁ b c} {g₁' g₂' : G.Hom₁ b' c'} (hg₁ : HEq g₁ g₁') (hg₂ : HEq g₂ g₂')
    {β₁ β₂ : G.Hom₂ g₁ g₂} {β₁' β₂' : G.Hom₂ g₁' g₂'} (hβ₁ : HEq β₁ β₁') (hβ₂ : HEq β₂ β₂')
    {Ψ : G.Hom₃ β₁ β₂} {Ψ' : G.Hom₃ β₁' β₂'} (hΨ : HEq Ψ Ψ')
    {f : G.Hom₁ a b} {f' : G.Hom₁ a' b'} (hf : HEq f f') :
    HEq (G.whiskerR₃ Ψ f) (G.whiskerR₃ Ψ' f') := by
  cases ha; cases hb; cases hc; cases hg₁; cases hg₂; cases hβ₁; cases hβ₂; cases hΨ; cases hf; exact HEq.rfl

private theorem gray_inter_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g₁ g₂ : G.Hom₁ b c} {g₁' g₂' : G.Hom₁ b' c'} (hg₁ : HEq g₁ g₁') (hg₂ : HEq g₂ g₂')
    {f₁ f₂ : G.Hom₁ a b} {f₁' f₂' : G.Hom₁ a' b'} (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂')
    {β : G.Hom₂ g₁ g₂} {β' : G.Hom₂ g₁' g₂'} (hβ : HEq β β')
    {α : G.Hom₂ f₁ f₂} {α' : G.Hom₂ f₁' f₂'} (hα : HEq α α') :
    HEq (G.inter β α) (G.inter β' α') := by
  cases ha; cases hb; cases hc; cases hg₁; cases hg₂; cases hf₁; cases hf₂; cases hβ; cases hα; exact HEq.rfl

private theorem gray_interInv_heq {G : GrayCategory} {a b c a' b' c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g₁ g₂ : G.Hom₁ b c} {g₁' g₂' : G.Hom₁ b' c'} (hg₁ : HEq g₁ g₁') (hg₂ : HEq g₂ g₂')
    {f₁ f₂ : G.Hom₁ a b} {f₁' f₂' : G.Hom₁ a' b'} (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂')
    {β : G.Hom₂ g₁ g₂} {β' : G.Hom₂ g₁' g₂'} (hβ : HEq β β')
    {α : G.Hom₂ f₁ f₂} {α' : G.Hom₂ f₁' f₂'} (hα : HEq α α') :
    HEq (G.interInv β α) (G.interInv β' α') := by
  cases ha; cases hb; cases hc; cases hg₁; cases hg₂; cases hf₁; cases hf₂; cases hβ; cases hα; exact HEq.rfl

private theorem map₁_comp_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ : Δ.Hom₁ b c} {f₁ : Δ.Hom₁ a b} {g₂ : E.Hom₁ y z} {f₂ : E.Hom₁ x y}
    (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) :
    HEq (σ.map₁ (Δ.comp₁ g₁ f₁)) (p.map₁ (E.comp₁ g₂ f₂)) := by
  rw [σ.map_comp₁, p.map_comp₁]; exact gray_comp₁_heq ha hb hc hg hf

private theorem map₁_id_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a : Δ.Obj} {x : E.Obj} (h : σ.map₀ a = p.map₀ x) :
    HEq (σ.map₁ (Δ.id₁ a)) (p.map₁ (E.id₁ x)) := by
  rw [σ.map_id₁, p.map_id₁]; exact gray_id₁_heq h

private theorem map₂_id_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b : Δ.Obj} {x y : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y)
    {f₁ : Δ.Hom₁ a b} {f₂ : E.Hom₁ x y} (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) :
    HEq (σ.map₂ ((Δ.hom a b).id₁ f₁)) (p.map₂ ((E.hom x y).id₁ f₂)) := by
  rw [σ.map_id₂, p.map_id₂]; exact gray_id₂_heq ha hb hf

private theorem map₂_vcomp_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b : Δ.Obj} {x y : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y)
    {f₁ g₁ h₁ : Δ.Hom₁ a b} {f₂ g₂ h₂ : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hh : HEq (σ.map₁ h₁) (p.map₁ h₂))
    {β₁ : Δ.Hom₂ g₁ h₁} {α₁ : Δ.Hom₂ f₁ g₁} {β₂ : E.Hom₂ g₂ h₂} {α₂ : E.Hom₂ f₂ g₂}
    (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂)) (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) :
    HEq (σ.map₂ ((Δ.hom a b).comp₁ β₁ α₁)) (p.map₂ ((E.hom x y).comp₁ β₂ α₂)) := by
  rw [σ.map_vcomp₂, p.map_vcomp₂]; exact gray_vcomp₂_heq ha hb hf hg hh hβ hα

private theorem map₃_id_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b : Δ.Obj} {x y : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y)
    {f₁ g₁ : Δ.Hom₁ a b} {f₂ g₂ : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hg : HEq (σ.map₁ g₁) (p.map₁ g₂))
    {α₁ : Δ.Hom₂ f₁ g₁} {α₂ : E.Hom₂ f₂ g₂} (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) :
    HEq (σ.map₃ ((Δ.hom a b).id₂ α₁)) (p.map₃ ((E.hom x y).id₂ α₂)) := by
  rw [σ.map_id₃, p.map_id₃]; exact gray_id₃_heq ha hb hf hg hα

private theorem map₃_vcomp_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b : Δ.Obj} {x y : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y)
    {f₁ g₁ : Δ.Hom₁ a b} {f₂ g₂ : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hg : HEq (σ.map₁ g₁) (p.map₁ g₂))
    {α₁ β₁ γ₁ : Δ.Hom₂ f₁ g₁} {α₂ β₂ γ₂ : E.Hom₂ f₂ g₂}
    (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂)) (hγ : HEq (σ.map₂ γ₁) (p.map₂ γ₂))
    {Ψ₁ : Δ.Hom₃ β₁ γ₁} {Φ₁ : Δ.Hom₃ α₁ β₁} {Ψ₂ : E.Hom₃ β₂ γ₂} {Φ₂ : E.Hom₃ α₂ β₂}
    (hΨ : HEq (σ.map₃ Ψ₁) (p.map₃ Ψ₂)) (hΦ : HEq (σ.map₃ Φ₁) (p.map₃ Φ₂)) :
    HEq (σ.map₃ ((Δ.hom a b).vcomp Ψ₁ Φ₁)) (p.map₃ ((E.hom x y).vcomp Ψ₂ Φ₂)) := by
  rw [σ.map_vcomp₃, p.map_vcomp₃]; exact gray_vcomp₃_heq ha hb hf hg hα hβ hγ hΨ hΦ

private theorem map₃_hcomp_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b : Δ.Obj} {x y : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y)
    {f₁ g₁ h₁ : Δ.Hom₁ a b} {f₂ g₂ h₂ : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hh : HEq (σ.map₁ h₁) (p.map₁ h₂))
    {β₁ β₁' : Δ.Hom₂ g₁ h₁} {α₁ α₁' : Δ.Hom₂ f₁ g₁}
    {β₂ β₂' : E.Hom₂ g₂ h₂} {α₂ α₂' : E.Hom₂ f₂ g₂}
    (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂)) (hβ' : HEq (σ.map₂ β₁') (p.map₂ β₂'))
    (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) (hα' : HEq (σ.map₂ α₁') (p.map₂ α₂'))
    {Ψ₁ : Δ.Hom₃ β₁ β₁'} {Φ₁ : Δ.Hom₃ α₁ α₁'} {Ψ₂ : E.Hom₃ β₂ β₂'} {Φ₂ : E.Hom₃ α₂ α₂'}
    (hΨ : HEq (σ.map₃ Ψ₁) (p.map₃ Ψ₂)) (hΦ : HEq (σ.map₃ Φ₁) (p.map₃ Φ₂)) :
    HEq (σ.map₃ ((Δ.hom a b).hcomp Ψ₁ Φ₁)) (p.map₃ ((E.hom x y).hcomp Ψ₂ Φ₂)) :=
  (heq_of_eqToHom₂_conj_id (σ.map_vcomp₂ β₁ α₁) (σ.map_vcomp₂ β₁' α₁') (σ.map_hcomp₃ Ψ₁ Φ₁)).trans
    ((gray_hcomp₃_heq ha hb hf hg hh hβ hβ' hα hα' hΨ hΦ).trans
      (heq_of_eqToHom₂_conj_id (p.map_vcomp₂ β₂ α₂) (p.map_vcomp₂ β₂' α₂') (p.map_hcomp₃ Ψ₂ Φ₂)).symm)

private theorem map₂_whiskerL_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ : Δ.Hom₁ b c} {g₂ : E.Hom₁ y z} (hg : HEq (σ.map₁ g₁) (p.map₁ g₂))
    {f₁ f₁' : Δ.Hom₁ a b} {f₂ f₂' : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hf' : HEq (σ.map₁ f₁') (p.map₁ f₂'))
    {α₁ : Δ.Hom₂ f₁ f₁'} {α₂ : E.Hom₂ f₂ f₂'} (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) :
    HEq (σ.map₂ (Δ.whiskerL₂ g₁ α₁)) (p.map₂ (E.whiskerL₂ g₂ α₂)) :=
  (heq_of_eqToHom₁_conj (σ.map_comp₁ g₁ f₁) (σ.map_comp₁ g₁ f₁') (σ.map_whiskerL₂ g₁ α₁)).trans
    ((gray_whiskerL₂_heq ha hb hc hg hf hf' hα).trans
      (heq_of_eqToHom₁_conj (p.map_comp₁ g₂ f₂) (p.map_comp₁ g₂ f₂') (p.map_whiskerL₂ g₂ α₂)).symm)

private theorem map₂_whiskerR_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ g₁' : Δ.Hom₁ b c} {g₂ g₂' : E.Hom₁ y z}
    (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hg' : HEq (σ.map₁ g₁') (p.map₁ g₂'))
    {β₁ : Δ.Hom₂ g₁ g₁'} {β₂ : E.Hom₂ g₂ g₂'} (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂))
    {f₁ : Δ.Hom₁ a b} {f₂ : E.Hom₁ x y} (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) :
    HEq (σ.map₂ (Δ.whiskerR₂ β₁ f₁)) (p.map₂ (E.whiskerR₂ β₂ f₂)) :=
  (heq_of_eqToHom₁_conj (σ.map_comp₁ g₁ f₁) (σ.map_comp₁ g₁' f₁) (σ.map_whiskerR₂ β₁ f₁)).trans
    ((gray_whiskerR₂_heq ha hb hc hg hg' hβ hf).trans
      (heq_of_eqToHom₁_conj (p.map_comp₁ g₂ f₂) (p.map_comp₁ g₂' f₂) (p.map_whiskerR₂ β₂ f₂)).symm)

private theorem map₃_whiskerL_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ : Δ.Hom₁ b c} {g₂ : E.Hom₁ y z} (hg : HEq (σ.map₁ g₁) (p.map₁ g₂))
    {f₁ f₁' : Δ.Hom₁ a b} {f₂ f₂' : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hf' : HEq (σ.map₁ f₁') (p.map₁ f₂'))
    {α₁ α₁' : Δ.Hom₂ f₁ f₁'} {α₂ α₂' : E.Hom₂ f₂ f₂'}
    (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) (hα' : HEq (σ.map₂ α₁') (p.map₂ α₂'))
    {Φ₁ : Δ.Hom₃ α₁ α₁'} {Φ₂ : E.Hom₃ α₂ α₂'} (hΦ : HEq (σ.map₃ Φ₁) (p.map₃ Φ₂)) :
    HEq (σ.map₃ (Δ.whiskerL₃ g₁ Φ₁)) (p.map₃ (E.whiskerL₃ g₂ Φ₂)) :=
  (heq_of_eqToHom₂_conj (σ.map_comp₁ g₁ f₁) (σ.map_comp₁ g₁ f₁')
    (σ.map_whiskerL₂ g₁ α₁) (σ.map_whiskerL₂ g₁ α₁') (σ.map_whiskerL₃ g₁ Φ₁)).trans
    ((gray_whiskerL₃_heq ha hb hc hg hf hf' hα hα' hΦ).trans
      (heq_of_eqToHom₂_conj (p.map_comp₁ g₂ f₂) (p.map_comp₁ g₂ f₂')
        (p.map_whiskerL₂ g₂ α₂) (p.map_whiskerL₂ g₂ α₂') (p.map_whiskerL₃ g₂ Φ₂)).symm)

private theorem map₃_whiskerR_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ g₁' : Δ.Hom₁ b c} {g₂ g₂' : E.Hom₁ y z}
    (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hg' : HEq (σ.map₁ g₁') (p.map₁ g₂'))
    {β₁ β₁' : Δ.Hom₂ g₁ g₁'} {β₂ β₂' : E.Hom₂ g₂ g₂'}
    (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂)) (hβ' : HEq (σ.map₂ β₁') (p.map₂ β₂'))
    {Ψ₁ : Δ.Hom₃ β₁ β₁'} {Ψ₂ : E.Hom₃ β₂ β₂'} (hΨ : HEq (σ.map₃ Ψ₁) (p.map₃ Ψ₂))
    {f₁ : Δ.Hom₁ a b} {f₂ : E.Hom₁ x y} (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) :
    HEq (σ.map₃ (Δ.whiskerR₃ Ψ₁ f₁)) (p.map₃ (E.whiskerR₃ Ψ₂ f₂)) :=
  (heq_of_eqToHom₂_conj (σ.map_comp₁ g₁ f₁) (σ.map_comp₁ g₁' f₁)
    (σ.map_whiskerR₂ β₁ f₁) (σ.map_whiskerR₂ β₁' f₁) (σ.map_whiskerR₃ Ψ₁ f₁)).trans
    ((gray_whiskerR₃_heq ha hb hc hg hg' hβ hβ' hΨ hf).trans
      (heq_of_eqToHom₂_conj (p.map_comp₁ g₂ f₂) (p.map_comp₁ g₂' f₂)
        (p.map_whiskerR₂ β₂ f₂) (p.map_whiskerR₂ β₂' f₂) (p.map_whiskerR₃ Ψ₂ f₂)).symm)

private theorem map₃_inter_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ g₁' : Δ.Hom₁ b c} {g₂ g₂' : E.Hom₁ y z}
    (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hg' : HEq (σ.map₁ g₁') (p.map₁ g₂'))
    {f₁ f₁' : Δ.Hom₁ a b} {f₂ f₂' : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hf' : HEq (σ.map₁ f₁') (p.map₁ f₂'))
    {β₁ : Δ.Hom₂ g₁ g₁'} {β₂ : E.Hom₂ g₂ g₂'} (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂))
    {α₁ : Δ.Hom₂ f₁ f₁'} {α₂ : E.Hom₂ f₂ f₂'} (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) :
    HEq (σ.map₃ (Δ.inter β₁ α₁)) (p.map₃ (E.inter β₂ α₂)) :=
  (heq_of_eqToHom₂_conj (σ.map_comp₁ g₁ f₁) (σ.map_comp₁ g₁' f₁')
    (σ.toGrayFunctor.map_interSrc β₁ α₁) (σ.toGrayFunctor.map_interTgt β₁ α₁)
    (σ.map_inter β₁ α₁ (σ.toGrayFunctor.map_interSrc β₁ α₁) (σ.toGrayFunctor.map_interTgt β₁ α₁))).trans
    ((gray_inter_heq ha hb hc hg hg' hf hf' hβ hα).trans
      (heq_of_eqToHom₂_conj (p.map_comp₁ g₂ f₂) (p.map_comp₁ g₂' f₂')
        (p.toGrayFunctor.map_interSrc β₂ α₂) (p.toGrayFunctor.map_interTgt β₂ α₂)
        (p.map_inter β₂ α₂ (p.toGrayFunctor.map_interSrc β₂ α₂) (p.toGrayFunctor.map_interTgt β₂ α₂))).symm)

private theorem map₃_interInv_heq {Δ Γ E : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (p : StrictGrayFunctor E Γ)
    {a b c : Δ.Obj} {x y z : E.Obj}
    (ha : σ.map₀ a = p.map₀ x) (hb : σ.map₀ b = p.map₀ y) (hc : σ.map₀ c = p.map₀ z)
    {g₁ g₁' : Δ.Hom₁ b c} {g₂ g₂' : E.Hom₁ y z}
    (hg : HEq (σ.map₁ g₁) (p.map₁ g₂)) (hg' : HEq (σ.map₁ g₁') (p.map₁ g₂'))
    {f₁ f₁' : Δ.Hom₁ a b} {f₂ f₂' : E.Hom₁ x y}
    (hf : HEq (σ.map₁ f₁) (p.map₁ f₂)) (hf' : HEq (σ.map₁ f₁') (p.map₁ f₂'))
    {β₁ : Δ.Hom₂ g₁ g₁'} {β₂ : E.Hom₂ g₂ g₂'} (hβ : HEq (σ.map₂ β₁) (p.map₂ β₂))
    {α₁ : Δ.Hom₂ f₁ f₁'} {α₂ : E.Hom₂ f₂ f₂'} (hα : HEq (σ.map₂ α₁) (p.map₂ α₂)) :
    HEq (σ.map₃ (Δ.interInv β₁ α₁)) (p.map₃ (E.interInv β₂ α₂)) := by
  have hinv : ∀ {G H : GrayCategory} (F : GrayFunctor G H) {a b c : G.Obj}
      {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b} (β : G.Hom₂ g g') (α : G.Hom₂ f f'),
      HEq (F.map₃ (G.interInv β α)) (H.interInv (F.map₂ β) (F.map₂ α)) := by
    intro G H F a b c g g' f f' β α
    have hc1 := F.map_comp₁ g f
    have hc2 := F.map_comp₁ g' f'
    have hsrc := F.map_interSrc β α
    have htgt := F.map_interTgt β α
    have hF_inv : (H.hom (F.map₀ a) (F.map₀ c)).vcomp
        ((H.hom (F.map₀ a) (F.map₀ c)).eqToHom₂ hsrc)
        ((H.hom (F.map₀ a) (F.map₀ c)).whiskerL (H.eqToHom₂ hc2) (F.map₃ (G.interInv β α))) =
      (H.hom (F.map₀ a) (F.map₀ c)).vcomp
        ((H.hom (F.map₀ a) (F.map₀ c)).whiskerR (H.interInv (F.map₂ β) (F.map₂ α)) (H.eqToHom₂ hc1))
        ((H.hom (F.map₀ a) (F.map₀ c)).eqToHom₂ htgt) := by
      have hm := F.map_inter β α hsrc htgt
      have hL := congrArg (fun z => (H.hom (F.map₀ a) (F.map₀ c)).vcomp
        ((H.hom (F.map₀ a) (F.map₀ c)).whiskerR (H.interInv (F.map₂ β) (F.map₂ α)) (H.eqToHom₂ hc1)) z) hm
      rw [← (H.hom _ _).vcomp_assoc _ _ ((H.hom _ _).eqToHom₂ hsrc)] at hL
      unfold Strict2Cat.whiskerR Strict2CatCore.whiskerR at hL
      rw [(H.hom _ _).interchange, H.inter_inv_comp, (H.hom _ _).id_vcomp,
          (H.hom _ _).hcomp_id, (H.hom _ _).id_vcomp] at hL
      have hR := congrArg (fun z => (H.hom (F.map₀ a) (F.map₀ c)).vcomp z
        ((H.hom (F.map₀ a) (F.map₀ c)).whiskerL (H.eqToHom₂ hc2) (F.map₃ (G.interInv β α)))) hL
      rw [(H.hom _ _).vcomp_assoc, (H.hom _ _).vcomp_assoc] at hR
      unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL at hR
      rw [(H.hom _ _).interchange, (H.hom _ _).id_vcomp, ← F.map_vcomp₃, G.inter_comp_inv,
          F.map_id₃, (H.hom _ _).hcomp_id, (H.hom _ _).vcomp_id] at hR
      exact hR.symm
    exact heq_of_eqToHom₂_conj hc1 hc2 htgt hsrc hF_inv
  exact (hinv σ.toGrayFunctor β₁ α₁).trans
    ((gray_interInv_heq ha hb hc hg hg' hf hf' hβ hα).trans (hinv p.toGrayFunctor β₂ α₂).symm)

/-- Objects of the strict pullback `Δ ×_Γ A.total`. -/
abbrev Obj {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) : Type :=
  { p : Δ.Obj × A.total.Obj // σ.map₀ p.1 = A.proj.map₀ p.2 }

/-- Hom strict 2-category core of the pullback `Δ ×_Γ A.total`. -/
abbrev homCore {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    (x y : Obj σ A) : Strict2CatCore where
  Obj := { q : Δ.Hom₁ x.1.1 y.1.1 × A.total.Hom₁ x.1.2 y.1.2 // HEq (σ.map₁ q.1) (A.proj.map₁ q.2) }
  Hom f g := { r : Δ.Hom₂ f.1.1 g.1.1 × A.total.Hom₂ f.1.2 g.1.2 // HEq (σ.map₂ r.1) (A.proj.map₂ r.2) }
  Hom2 α β := { s : Δ.Hom₃ α.1.1 β.1.1 × A.total.Hom₃ α.1.2 β.1.2 // HEq (σ.map₃ s.1) (A.proj.map₃ s.2) }
  id₁ f := ⟨((Δ.hom _ _).id₁ f.1.1, (A.total.hom _ _).id₁ f.1.2), map₂_id_heq σ A.proj x.2 y.2 f.2⟩
  comp₁ := fun {f g h} β α => ⟨((Δ.hom _ _).comp₁ β.1.1 α.1.1, (A.total.hom _ _).comp₁ β.1.2 α.1.2),
    map₂_vcomp_heq σ A.proj x.2 y.2 f.2 g.2 h.2 β.2 α.2⟩
  id_comp₁ α := Subtype.ext (Prod.ext ((Δ.hom _ _).id_comp₁ α.1.1) ((A.total.hom _ _).id_comp₁ α.1.2))
  comp₁_id α := Subtype.ext (Prod.ext ((Δ.hom _ _).comp₁_id α.1.1) ((A.total.hom _ _).comp₁_id α.1.2))
  assoc₁ γ β α := Subtype.ext (Prod.ext ((Δ.hom _ _).assoc₁ γ.1.1 β.1.1 α.1.1) ((A.total.hom _ _).assoc₁ γ.1.2 β.1.2 α.1.2))
  id₂ := fun {f g} α => ⟨((Δ.hom _ _).id₂ α.1.1, (A.total.hom _ _).id₂ α.1.2),
    map₃_id_heq σ A.proj x.2 y.2 f.2 g.2 α.2⟩
  vcomp := fun {f g} {α β γ} Ψ Φ => ⟨((Δ.hom _ _).vcomp Ψ.1.1 Φ.1.1, (A.total.hom _ _).vcomp Ψ.1.2 Φ.1.2),
    map₃_vcomp_heq σ A.proj x.2 y.2 f.2 g.2 α.2 β.2 γ.2 Ψ.2 Φ.2⟩
  id_vcomp Φ := Subtype.ext (Prod.ext ((Δ.hom _ _).id_vcomp Φ.1.1) ((A.total.hom _ _).id_vcomp Φ.1.2))
  vcomp_id Φ := Subtype.ext (Prod.ext ((Δ.hom _ _).vcomp_id Φ.1.1) ((A.total.hom _ _).vcomp_id Φ.1.2))
  vcomp_assoc Θ Ψ Φ := Subtype.ext (Prod.ext ((Δ.hom _ _).vcomp_assoc Θ.1.1 Ψ.1.1 Φ.1.1) ((A.total.hom _ _).vcomp_assoc Θ.1.2 Ψ.1.2 Φ.1.2))
  hcomp := fun {f g h} {β₁ β₂} {α₁ α₂} Ψ Φ => ⟨((Δ.hom _ _).hcomp Ψ.1.1 Φ.1.1, (A.total.hom _ _).hcomp Ψ.1.2 Φ.1.2),
    map₃_hcomp_heq σ A.proj x.2 y.2 f.2 g.2 h.2 β₁.2 β₂.2 α₁.2 α₂.2 Ψ.2 Φ.2⟩
  hcomp_id β α := Subtype.ext (Prod.ext ((Δ.hom _ _).hcomp_id β.1.1 α.1.1) ((A.total.hom _ _).hcomp_id β.1.2 α.1.2))
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := Subtype.ext (Prod.ext
    ((Δ.hom _ _).interchange Ψ₂.1.1 Ψ₁.1.1 Φ₂.1.1 Φ₁.1.1)
    ((A.total.hom _ _).interchange Ψ₂.1.2 Ψ₁.1.2 Φ₂.1.2 Φ₁.1.2))

private theorem homCore_eqToHom₁_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (homCore σ A x y).Obj} (h : f = g) :
    ((homCore σ A x y).eqToHom₁ h).1.1 = (Δ.hom _ _).eqToHom₁ (congrArg (fun u => u.1.1) h) := by
  cases h; rfl

private theorem homCore_eqToHom₁_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (homCore σ A x y).Obj} (h : f = g) :
    ((homCore σ A x y).eqToHom₁ h).1.2 = (A.total.hom _ _).eqToHom₁ (congrArg (fun u => u.1.2) h) := by
  cases h; rfl

private theorem homCore_eqToHom₂_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (homCore σ A x y).Obj}
    {α β : (homCore σ A x y).Hom f g} (h : α = β) :
    ((homCore σ A x y).eqToHom₂ h).1.1 = (Δ.hom _ _).eqToHom₂ (congrArg (fun u => u.1.1) h) := by
  cases h; rfl

private theorem homCore_eqToHom₂_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (homCore σ A x y).Obj}
    {α β : (homCore σ A x y).Hom f g} (h : α = β) :
    ((homCore σ A x y).eqToHom₂ h).1.2 = (A.total.hom _ _).eqToHom₂ (congrArg (fun u => u.1.2) h) := by
  cases h; rfl

/-- Hom strict 2-category of the pullback `Δ ×_Γ A.total`. -/
abbrev hom {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    (x y : Obj σ A) : Strict2Cat where
  toStrict2CatCore := homCore σ A x y
  id_hcomp Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_fst]; exact (Δ.hom _ _).id_hcomp Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_snd]; exact (A.total.hom _ _).id_hcomp Φ.1.2
  hcomp_id_right Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_fst]; exact (Δ.hom _ _).hcomp_id_right Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_snd]; exact (A.total.hom _ _).hcomp_id_right Φ.1.2
  hcomp_assoc Θ Ψ Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_fst]; exact (Δ.hom _ _).hcomp_assoc Θ.1.1 Ψ.1.1 Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [homCore_eqToHom₂_snd]; exact (A.total.hom _ _).hcomp_assoc Θ.1.2 Ψ.1.2 Φ.1.2

private theorem hom_eqToHom₁_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (hom σ A x y).Obj} (h : f = g) :
    ((hom σ A x y).eqToHom₁ h).1.1 = (Δ.hom _ _).eqToHom₁ (congrArg (fun u => u.1.1) h) := by
  cases h; rfl

private theorem hom_eqToHom₁_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (hom σ A x y).Obj} (h : f = g) :
    ((hom σ A x y).eqToHom₁ h).1.2 = (A.total.hom _ _).eqToHom₁ (congrArg (fun u => u.1.2) h) := by
  cases h; rfl

private theorem hom_eqToHom₂_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (hom σ A x y).Obj}
    {α β : (hom σ A x y).Hom f g} (h : α = β) :
    ((hom σ A x y).eqToHom₂ h).1.1 = (Δ.hom _ _).eqToHom₂ (congrArg (fun u => u.1.1) h) := by
  cases h; rfl

private theorem hom_eqToHom₂_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g : (hom σ A x y).Obj}
    {α β : (hom σ A x y).Hom f g} (h : α = β) :
    ((hom σ A x y).eqToHom₂ h).1.2 = (A.total.hom _ _).eqToHom₂ (congrArg (fun u => u.1.2) h) := by
  cases h; rfl

private theorem hom_whiskerL_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g h : (hom σ A x y).Obj}
    (β : (hom σ A x y).Hom g h) {α₁ α₂ : (hom σ A x y).Hom f g} (Φ : (hom σ A x y).Hom2 α₁ α₂) :
    ((hom σ A x y).whiskerL β Φ).1.1 = (Δ.hom _ _).whiskerL β.1.1 Φ.1.1 := rfl

private theorem hom_whiskerL_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g h : (hom σ A x y).Obj}
    (β : (hom σ A x y).Hom g h) {α₁ α₂ : (hom σ A x y).Hom f g} (Φ : (hom σ A x y).Hom2 α₁ α₂) :
    ((hom σ A x y).whiskerL β Φ).1.2 = (A.total.hom _ _).whiskerL β.1.2 Φ.1.2 := rfl

private theorem hom_whiskerR_fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g h : (hom σ A x y).Obj}
    {β₁ β₂ : (hom σ A x y).Hom g h} (Ψ : (hom σ A x y).Hom2 β₁ β₂) (α : (hom σ A x y).Hom f g) :
    ((hom σ A x y).whiskerR Ψ α).1.1 = (Δ.hom _ _).whiskerR Ψ.1.1 α.1.1 := rfl

private theorem hom_whiskerR_snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ)
    {x y : Obj σ A} {f g h : (hom σ A x y).Obj}
    {β₁ β₂ : (hom σ A x y).Hom g h} (Ψ : (hom σ A x y).Hom2 β₁ β₂) (α : (hom σ A x y).Hom f g) :
    ((hom σ A x y).whiskerR Ψ α).1.2 = (A.total.hom _ _).whiskerR Ψ.1.2 α.1.2 := rfl

private theorem pb_nat_square_congr (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {q₁ q₂ : K.Hom x₂ y₂} {p₁ p₂ : K.Hom x₁ y₁}
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {Ψ : K.Hom2 B₁ B₂}
    {h1 : K.comp₁ q₁ A₁ = K.comp₁ B₁ p₁} {h2 : K.comp₁ q₁ A₂ = K.comp₁ B₂ p₁}
    {h1' : K.comp₁ q₂ A₁ = K.comp₁ B₁ p₂} {h2' : K.comp₁ q₂ A₂ = K.comp₁ B₂ p₂}
    (h : K.vcomp (K.eqToHom₂ h2') (K.whiskerL q₂ Φ) = K.vcomp (K.whiskerR Ψ p₂) (K.eqToHom₂ h1')) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL q₁ Φ) = K.vcomp (K.whiskerR Ψ p₁) (K.eqToHom₂ h1) := by
  cases hq; cases hp; exact h

/-- Underlying `GrayCore` of the strict pullback `Δ ×_Γ A.total`. -/
abbrev core {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) : GrayCore where
  Obj := Obj σ A
  hom x y := hom σ A x y
  id₁ x := ⟨(Δ.id₁ x.1.1, A.total.id₁ x.1.2), map₁_id_heq σ A.proj x.2⟩
  comp₁ := fun {a b c} g f => ⟨(Δ.comp₁ g.1.1 f.1.1, A.total.comp₁ g.1.2 f.1.2),
    map₁_comp_heq σ A.proj a.2 b.2 c.2 g.2 f.2⟩
  id_comp₁ f := Subtype.ext (Prod.ext (Δ.id_comp₁ f.1.1) (A.total.id_comp₁ f.1.2))
  comp₁_id f := Subtype.ext (Prod.ext (Δ.comp₁_id f.1.1) (A.total.comp₁_id f.1.2))
  assoc₁ h g f := Subtype.ext (Prod.ext (Δ.assoc₁ h.1.1 g.1.1 f.1.1) (A.total.assoc₁ h.1.2 g.1.2 f.1.2))
  whiskerL₂ := fun {a b c} g {f f'} α => ⟨(Δ.whiskerL₂ g.1.1 α.1.1, A.total.whiskerL₂ g.1.2 α.1.2),
    map₂_whiskerL_heq σ A.proj a.2 b.2 c.2 g.2 f.2 f'.2 α.2⟩
  whiskerR₂ := fun {a b c} {g g'} β f => ⟨(Δ.whiskerR₂ β.1.1 f.1.1, A.total.whiskerR₂ β.1.2 f.1.2),
    map₂_whiskerR_heq σ A.proj a.2 b.2 c.2 g.2 g'.2 β.2 f.2⟩
  whiskerL₃ := fun {a b c} g {f f'} {α α'} Φ => ⟨(Δ.whiskerL₃ g.1.1 Φ.1.1, A.total.whiskerL₃ g.1.2 Φ.1.2),
    map₃_whiskerL_heq σ A.proj a.2 b.2 c.2 g.2 f.2 f'.2 α.2 α'.2 Φ.2⟩
  whiskerR₃ := fun {a b c} {g g'} {β β'} Ψ f => ⟨(Δ.whiskerR₃ Ψ.1.1 f.1.1, A.total.whiskerR₃ Ψ.1.2 f.1.2),
    map₃_whiskerR_heq σ A.proj a.2 b.2 c.2 g.2 g'.2 β.2 β'.2 Ψ.2 f.2⟩
  whiskerL₂_id {_ _ _} g f := Subtype.ext (Prod.ext (Δ.whiskerL₂_id g.1.1 f.1.1) (A.total.whiskerL₂_id g.1.2 f.1.2))
  whiskerL₂_comp {_ _ _} g {_ _ _} α₂ α₁ := Subtype.ext (Prod.ext (Δ.whiskerL₂_comp g.1.1 α₂.1.1 α₁.1.1) (A.total.whiskerL₂_comp g.1.2 α₂.1.2 α₁.1.2))
  whiskerL₃_id {_ _ _} g {_ _} α := Subtype.ext (Prod.ext (Δ.whiskerL₃_id g.1.1 α.1.1) (A.total.whiskerL₃_id g.1.2 α.1.2))
  whiskerL₃_vcomp {_ _ _} g {_ _ _ _ _} Φ₂ Φ₁ := Subtype.ext (Prod.ext (Δ.whiskerL₃_vcomp g.1.1 Φ₂.1.1 Φ₁.1.1) (A.total.whiskerL₃_vcomp g.1.2 Φ₂.1.2 Φ₁.1.2))
  whiskerL₃_hcomp {_ _ _} g {_ _ _ _ _ _ _} Ψ Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst]; exact Δ.whiskerL₃_hcomp g.1.1 Ψ.1.1 Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd]; exact A.total.whiskerL₃_hcomp g.1.2 Ψ.1.2 Φ.1.2
  whiskerR₂_id {_ _ _} g f := Subtype.ext (Prod.ext (Δ.whiskerR₂_id g.1.1 f.1.1) (A.total.whiskerR₂_id g.1.2 f.1.2))
  whiskerR₂_comp {_ _ _ _ _ _} β₂ β₁ f := Subtype.ext (Prod.ext (Δ.whiskerR₂_comp β₂.1.1 β₁.1.1 f.1.1) (A.total.whiskerR₂_comp β₂.1.2 β₁.1.2 f.1.2))
  whiskerR₃_id {_ _ _ _ _} β f := Subtype.ext (Prod.ext (Δ.whiskerR₃_id β.1.1 f.1.1) (A.total.whiskerR₃_id β.1.2 f.1.2))
  whiskerR₃_vcomp {_ _ _ _ _ _ _ _} Ψ₂ Ψ₁ f := Subtype.ext (Prod.ext (Δ.whiskerR₃_vcomp Ψ₂.1.1 Ψ₁.1.1 f.1.1) (A.total.whiskerR₃_vcomp Ψ₂.1.2 Ψ₁.1.2 f.1.2))
  whiskerR₃_hcomp {_ _ _ _ _ _ _ _ _ _} Ψ Φ f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst]; exact Δ.whiskerR₃_hcomp Ψ.1.1 Φ.1.1 f.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd]; exact A.total.whiskerR₃_hcomp Ψ.1.2 Φ.1.2 f.1.2
  id_whiskerL₂ {_ _ _ _} α := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_fst]; exact Δ.id_whiskerL₂ α.1.1
    · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_snd]; exact A.total.id_whiskerL₂ α.1.2
  whiskerR_id₂ {_ _ _ _} β := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_fst]; exact Δ.whiskerR_id₂ β.1.1
    · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_snd]; exact A.total.whiskerR_id₂ β.1.2
  comp_whiskerL₂ {_ _ _ _} h g {_ _} α := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_fst]; exact Δ.comp_whiskerL₂ h.1.1 g.1.1 α.1.1
    · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_snd]; exact A.total.comp_whiskerL₂ h.1.2 g.1.2 α.1.2
  whiskerR_comp₂ {_ _ _ _ _ _} γ g f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_fst]; exact Δ.whiskerR_comp₂ γ.1.1 g.1.1 f.1.1
    · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_snd]; exact A.total.whiskerR_comp₂ γ.1.2 g.1.2 f.1.2
  whisker_mid₂ {_ _ _ _} h {_ _} β f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_fst]; exact Δ.whisker_mid₂ h.1.1 β.1.1 f.1.1
    · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
      simp only [hom_eqToHom₁_snd]; exact A.total.whisker_mid₂ h.1.2 β.1.2 f.1.2
  id_whiskerL₃ {_ _ _ _ _ _} Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.id_whiskerL₃ Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.id_whiskerL₃ Φ.1.2
  whiskerR_id₃ {_ _ _ _ _ _} Ψ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.whiskerR_id₃ Ψ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.whiskerR_id₃ Ψ.1.2
  comp_whiskerL₃ {_ _ _ _} h g {_ _ _ _} Φ := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.comp_whiskerL₃ h.1.1 g.1.1 Φ.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.comp_whiskerL₃ h.1.2 g.1.2 Φ.1.2
  whiskerR_comp₃ {_ _ _ _ _ _ _ _} Θ g f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.whiskerR_comp₃ Θ.1.1 g.1.1 f.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.whiskerR_comp₃ Θ.1.2 g.1.2 f.1.2
  whisker_mid₃ {_ _ _ _} h {_ _ _ _} Ψ f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.whisker_mid₃ h.1.1 Ψ.1.1 f.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.whisker_mid₃ h.1.2 Ψ.1.2 f.1.2

/-- Full `GrayCategory` structure on the strict pullback `Δ ×_Γ A.total`. -/
abbrev grayCategory {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) : GrayCategory where
  toGrayCore := core σ A
  inter := fun {a b c} {g g'} {f f'} β α => ⟨(Δ.inter β.1.1 α.1.1, A.total.inter β.1.2 α.1.2),
    map₃_inter_heq σ A.proj a.2 b.2 c.2 g.2 g'.2 f.2 f'.2 β.2 α.2⟩
  interInv := fun {a b c} {g g'} {f f'} β α => ⟨(Δ.interInv β.1.1 α.1.1, A.total.interInv β.1.2 α.1.2),
    map₃_interInv_heq σ A.proj a.2 b.2 c.2 g.2 g'.2 f.2 f'.2 β.2 α.2⟩
  inter_inv_comp β α := Subtype.ext (Prod.ext (Δ.inter_inv_comp β.1.1 α.1.1) (A.total.inter_inv_comp β.1.2 α.1.2))
  inter_comp_inv β α := Subtype.ext (Prod.ext (Δ.inter_comp_inv β.1.1 α.1.1) (A.total.inter_comp_inv β.1.2 α.1.2))
  inter_natural Ψ Φ := Subtype.ext (Prod.ext (Δ.inter_natural Ψ.1.1 Φ.1.1) (A.total.inter_natural Ψ.1.2 Φ.1.2))
  inter_id_left {_ _ _} g {_ _} α := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = _
      simp only [hom_eqToHom₂_fst]; exact Δ.inter_id_left g.1.1 α.1.1
    · change (A.total.hom _ _).vcomp _ _ = _
      simp only [hom_eqToHom₂_snd]; exact A.total.inter_id_left g.1.2 α.1.2
  inter_id_right {_ _ _ _ _} β f := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = _
      simp only [hom_eqToHom₂_fst]; exact Δ.inter_id_right β.1.1 f.1.1
    · change (A.total.hom _ _).vcomp _ _ = _
      simp only [hom_eqToHom₂_snd]; exact A.total.inter_id_right β.1.2 f.1.2
  inter_comp_left {_ _ _ _ _ _ _ _} β₂ β₁ α := by
    apply Subtype.ext; apply Prod.ext
    · change Δ.inter _ _ = (Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ _)))
      simp only [hom_eqToHom₂_fst]; exact Δ.inter_comp_left β₂.1.1 β₁.1.1 α.1.1
    · change A.total.inter _ _ = (A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ _)))
      simp only [hom_eqToHom₂_snd]; exact A.total.inter_comp_left β₂.1.2 β₁.1.2 α.1.2
  inter_comp_right {_ _ _ _ _ _ _ _} β α₂ α₁ := by
    apply Subtype.ext; apply Prod.ext
    · change Δ.inter _ _ = (Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ ((Δ.hom _ _).vcomp _ _)))
      simp only [hom_eqToHom₂_fst]; exact Δ.inter_comp_right β.1.1 α₂.1.1 α₁.1.1
    · change A.total.inter _ _ = (A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ ((A.total.hom _ _).vcomp _ _)))
      simp only [hom_eqToHom₂_snd]; exact A.total.inter_comp_right β.1.2 α₂.1.2 α₁.1.2
  inter_whiskerL {_ _ _ _} h {_ _ _ _} β α := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.inter_whiskerL h.1.1 β.1.1 α.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.inter_whiskerL h.1.2 β.1.2 α.1.2
  inter_whiskerR {_ _ _ _ _ _ _ _} β α e := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.inter_whiskerR β.1.1 α.1.1 e.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.inter_whiskerR β.1.2 α.1.2 e.1.2
  inter_whiskerMid {_ _ _ _ _ _} γ g {_ _} α := by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact Δ.inter_whiskerMid γ.1.1 g.1.1 α.1.1
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact A.total.inter_whiskerMid γ.1.2 g.1.2 α.1.2

private theorem heq_map₁_of_eq {E Γ : GrayCategory} {F G : StrictGrayFunctor E Γ}
    (h : F = G) {a b : E.Obj} (f : E.Hom₁ a b) : HEq (F.map₁ f) (G.map₁ f) := by cases h; exact HEq.rfl

private theorem heq_map₂_of_eq {E Γ : GrayCategory} {F G : StrictGrayFunctor E Γ}
    (h : F = G) {a b : E.Obj} {f g : E.Hom₁ a b} (α : E.Hom₂ f g) : HEq (F.map₂ α) (G.map₂ α) := by cases h; exact HEq.rfl

private theorem heq_map₃_of_eq {E Γ : GrayCategory} {F G : StrictGrayFunctor E Γ}
    (h : F = G) {a b : E.Obj} {f g : E.Hom₁ a b} {α β : E.Hom₂ f g} (Φ : E.Hom₃ α β) : HEq (F.map₃ Φ) (G.map₃ Φ) := by cases h; exact HEq.rfl

/-- First projection `Δ ×_Γ A.total → Δ`. -/
abbrev fst {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) :
    StrictGrayFunctor (grayCategory σ A) Δ where
  toGrayFunctor :=
    { map₀ := fun x => x.1.1
      map₁ := fun f => f.1.1
      map₂ := fun α => α.1.1
      map₃ := fun Φ => Φ.1.1
      map_id₁ := fun _ => rfl
      map_comp₁ := fun _ _ => rfl
      map_id₂ := fun _ => rfl
      map_vcomp₂ := fun _ _ => rfl
      map_id₃ := fun _ => rfl
      map_vcomp₃ := fun _ _ => rfl
      map_whiskerL₂ := fun {_ _ _} _ {_ _} α => by
        change (Δ.hom _ _).comp₁ ((Δ.hom _ _).id₁ _) (Δ.whiskerL₂ _ α.1.1) =
               (Δ.hom _ _).comp₁ (Δ.whiskerL₂ _ α.1.1) ((Δ.hom _ _).id₁ _)
        rw [(Δ.hom _ _).id_comp₁, (Δ.hom _ _).comp₁_id]
      map_whiskerR₂ := fun {_ _ _ _ _} β _ => by
        change (Δ.hom _ _).comp₁ ((Δ.hom _ _).id₁ _) (Δ.whiskerR₂ β.1.1 _) =
               (Δ.hom _ _).comp₁ (Δ.whiskerR₂ β.1.1 _) ((Δ.hom _ _).id₁ _)
        rw [(Δ.hom _ _).id_comp₁, (Δ.hom _ _).comp₁_id]
      map_inter := fun β α _ _ => StrictGrayFunctor.id_whiskerL_eq_whiskerR (Δ.hom _ _) (Δ.inter β.1.1 α.1.1) _ _ }
  map_hcomp₃ := fun Ψ Φ => by simp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂, (Δ.hom _ _).id_vcomp, (Δ.hom _ _).vcomp_id]
  map_whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ => StrictGrayFunctor.id_whiskerL_eq_whiskerR (Δ.hom _ _) (Δ.whiskerL₃ g.1.1 Φ.1.1) _ _
  map_whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f => StrictGrayFunctor.id_whiskerL_eq_whiskerR (Δ.hom _ _) (Δ.whiskerR₃ Ψ.1.1 f.1.1) _ _

/-- Second projection `Δ ×_Γ A.total → A.total`. -/
abbrev snd {Δ Γ : GrayCategory} (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) :
    StrictGrayFunctor (grayCategory σ A) A.total where
  toGrayFunctor :=
    { map₀ := fun x => x.1.2
      map₁ := fun f => f.1.2
      map₂ := fun α => α.1.2
      map₃ := fun Φ => Φ.1.2
      map_id₁ := fun _ => rfl
      map_comp₁ := fun _ _ => rfl
      map_id₂ := fun _ => rfl
      map_vcomp₂ := fun _ _ => rfl
      map_id₃ := fun _ => rfl
      map_vcomp₃ := fun _ _ => rfl
      map_whiskerL₂ := fun {_ _ _} _ {_ _} α => by
        change (A.total.hom _ _).comp₁ ((A.total.hom _ _).id₁ _) (A.total.whiskerL₂ _ α.1.2) =
               (A.total.hom _ _).comp₁ (A.total.whiskerL₂ _ α.1.2) ((A.total.hom _ _).id₁ _)
        rw [(A.total.hom _ _).id_comp₁, (A.total.hom _ _).comp₁_id]
      map_whiskerR₂ := fun {_ _ _ _ _} β _ => by
        change (A.total.hom _ _).comp₁ ((A.total.hom _ _).id₁ _) (A.total.whiskerR₂ β.1.2 _) =
               (A.total.hom _ _).comp₁ (A.total.whiskerR₂ β.1.2 _) ((A.total.hom _ _).id₁ _)
        rw [(A.total.hom _ _).id_comp₁, (A.total.hom _ _).comp₁_id]
      map_inter := fun β α _ _ => StrictGrayFunctor.id_whiskerL_eq_whiskerR (A.total.hom _ _) (A.total.inter β.1.2 α.1.2) _ _ }
  map_hcomp₃ := fun Ψ Φ => by simp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂, (A.total.hom _ _).id_vcomp, (A.total.hom _ _).vcomp_id]
  map_whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ => StrictGrayFunctor.id_whiskerL_eq_whiskerR (A.total.hom _ _) (A.total.whiskerL₃ g.1.2 Φ.1.2) _ _
  map_whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f => StrictGrayFunctor.id_whiskerL_eq_whiskerR (A.total.hom _ _) (A.total.whiskerR₃ Ψ.1.2 f.1.2) _ _

/-- Universal pairing into the pullback `Δ ×_Γ A.total`: given `F : E → Δ` and `G : E → A.total`
such that `σ ∘ F = A.proj ∘ G`, constructs `⟨F, G⟩ : E → Δ ×_Γ A.total`. -/
def pair {E Δ Γ : GrayCategory} {σ : StrictGrayFunctor Δ Γ} {A : GrayDisplay Γ}
    (F : StrictGrayFunctor E Δ) (G : StrictGrayFunctor E A.total)
    (hcomm : StrictGrayFunctor.comp σ F = StrictGrayFunctor.comp A.proj G) :
    StrictGrayFunctor E (grayCategory σ A) where
  toGrayFunctor :=
    { map₀ := fun e => ⟨(F.map₀ e, G.map₀ e), congrArg (fun H => H.map₀ e) hcomm⟩
      map₁ := fun f => ⟨(F.map₁ f, G.map₁ f), heq_map₁_of_eq hcomm f⟩
      map₂ := fun α => ⟨(F.map₂ α, G.map₂ α), heq_map₂_of_eq hcomm α⟩
      map₃ := fun Φ => ⟨(F.map₃ Φ, G.map₃ Φ), heq_map₃_of_eq hcomm Φ⟩
      map_id₁ := fun e => Subtype.ext (Prod.ext (F.map_id₁ e) (G.map_id₁ e))
      map_comp₁ := fun g f => Subtype.ext (Prod.ext (F.map_comp₁ g f) (G.map_comp₁ g f))
      map_id₂ := fun f => Subtype.ext (Prod.ext (F.map_id₂ f) (G.map_id₂ f))
      map_vcomp₂ := fun β α => Subtype.ext (Prod.ext (F.map_vcomp₂ β α) (G.map_vcomp₂ β α))
      map_id₃ := fun α => Subtype.ext (Prod.ext (F.map_id₃ α) (G.map_id₃ α))
      map_vcomp₃ := fun Ψ Φ => Subtype.ext (Prod.ext (F.map_vcomp₃ Ψ Φ) (G.map_vcomp₃ Ψ Φ))
      map_whiskerL₂ := fun {_ _ _} g {_ _} α => by
        apply Subtype.ext; apply Prod.ext
        · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
          simp only [GrayCore.eqToHom₂, hom_eqToHom₁_fst]; exact F.map_whiskerL₂ g α
        · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
          simp only [GrayCore.eqToHom₂, hom_eqToHom₁_snd]; exact G.map_whiskerL₂ g α
      map_whiskerR₂ := fun {_ _ _ _ _} β f => by
        apply Subtype.ext; apply Prod.ext
        · change (Δ.hom _ _).comp₁ _ _ = (Δ.hom _ _).comp₁ _ _
          simp only [GrayCore.eqToHom₂, hom_eqToHom₁_fst]; exact F.map_whiskerR₂ β f
        · change (A.total.hom _ _).comp₁ _ _ = (A.total.hom _ _).comp₁ _ _
          simp only [GrayCore.eqToHom₂, hom_eqToHom₁_snd]; exact G.map_whiskerR₂ β f
      map_inter := fun β α _ _ => by
        apply Subtype.ext; apply Prod.ext
        · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
          simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
          apply pb_nat_square_congr (Δ.hom _ _)
          · exact hom_eqToHom₁_fst σ A _
          · exact hom_eqToHom₁_fst σ A _
          · exact F.map_inter β α (F.toGrayFunctor.map_interSrc β α) (F.toGrayFunctor.map_interTgt β α)
        · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
          simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
          apply pb_nat_square_congr (A.total.hom _ _)
          · exact hom_eqToHom₁_snd σ A _
          · exact hom_eqToHom₁_snd σ A _
          · exact G.map_inter β α (G.toGrayFunctor.map_interSrc β α) (G.toGrayFunctor.map_interTgt β α) }
  map_hcomp₃ := fun Ψ Φ => by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst]; exact F.map_hcomp₃ Ψ Φ
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd]; exact G.map_hcomp₃ Ψ Φ
  map_whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ => by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact F.map_whiskerL₃ g Φ
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact G.map_whiskerL₃ g Φ
  map_whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f => by
    apply Subtype.ext; apply Prod.ext
    · change (Δ.hom _ _).vcomp _ _ = (Δ.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_fst, hom_whiskerL_fst, hom_whiskerR_fst]
      apply pb_nat_square_congr (Δ.hom _ _)
      · exact hom_eqToHom₁_fst σ A _
      · exact hom_eqToHom₁_fst σ A _
      · exact F.map_whiskerR₃ Ψ f
    · change (A.total.hom _ _).vcomp _ _ = (A.total.hom _ _).vcomp _ _
      simp only [hom_eqToHom₂_snd, hom_whiskerL_snd, hom_whiskerR_snd]
      apply pb_nat_square_congr (A.total.hom _ _)
      · exact hom_eqToHom₁_snd σ A _
      · exact hom_eqToHom₁_snd σ A _
      · exact G.map_whiskerR₃ Ψ f

end PullbackGray

/-- **CwF Type Substitution (Reindexing / Pullback) `A[σ]`:**
Given a context morphism `σ : StrictGrayFunctor Δ Γ` and a type `A : GrayDisplay Γ`,
`GrayDisplay.pullback σ A : GrayDisplay Δ` is the strict pullback `Δ ×_Γ A.total → Δ`. -/
abbrev GrayDisplay.pullback {Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (A : GrayDisplay Γ) : GrayDisplay Δ where
  total := PullbackGray.grayCategory σ A
  proj := PullbackGray.fst σ A

/-- **CwF Term Substitution `t[σ]`:**
Given a context morphism `σ : StrictGrayFunctor Δ Γ` and a section `t : GraySection Γ A`,
`GraySection.subst σ t : GraySection Δ (A.pullback σ)` reindexes `t` along `σ`. -/
def GraySection.subst {Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (t : GraySection Γ A) :
    GraySection Δ (A.pullback σ) where
  toFunctor := PullbackGray.pair (StrictGrayFunctor.id Δ) (StrictGrayFunctor.comp t.toFunctor σ) (by
    rw [StrictGrayFunctor.comp_id, ← StrictGrayFunctor.comp_assoc, t.section_law, StrictGrayFunctor.id_comp])
  section_law := rfl

/-- **CwF Substitution Naturality:** `PullbackGray.snd σ A ∘ (t[σ]) = t ∘ σ`. -/
theorem GraySection.subst_snd {Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (t : GraySection Γ A) :
    StrictGrayFunctor.comp (PullbackGray.snd σ A) (GraySection.subst σ t).toFunctor =
      StrictGrayFunctor.comp t.toFunctor σ := by
  cases t with | mk tf _ => cases tf with | mk gf _ _ _ => cases gf; rfl

/-- Extensionality for `StrictGrayFunctor`: two strict Gray-functors with equal
pointwise action on 0-, 1-, 2-, and 3-cells are equal. -/
theorem StrictGrayFunctor.ext {G H : GrayCategory} {F₁ F₂ : StrictGrayFunctor G H}
    (h₀ : ∀ x, F₁.map₀ x = F₂.map₀ x)
    (h₁ : ∀ {a b} (f : G.Hom₁ a b), HEq (F₁.map₁ f) (F₂.map₁ f))
    (h₂ : ∀ {a b} {f g : G.Hom₁ a b} (α : G.Hom₂ f g), HEq (F₁.map₂ α) (F₂.map₂ α))
    (h₃ : ∀ {a b} {f g : G.Hom₁ a b} {α β : G.Hom₂ f g} (Φ : G.Hom₃ α β), HEq (F₁.map₃ Φ) (F₂.map₃ Φ)) :
    F₁ = F₂ := by
  cases F₁ with | mk g₁ _ _ _ =>
  cases F₂ with | mk g₂ _ _ _ =>
  cases g₁ with | mk m₀ m₁ m₂ m₃ _ _ _ _ _ _ _ _ _ =>
  cases g₂ with | mk m₀' m₁' m₂' m₃' _ _ _ _ _ _ _ _ _ =>
  dsimp only [GrayFunctor.map₀, GrayFunctor.map₁,
              GrayFunctor.map₂, GrayFunctor.map₃] at h₀ h₁ h₂ h₃
  have hm₀ : m₀ = m₀' := funext h₀
  subst hm₀
  have hm₁ : @m₁ = @m₁' := by
    funext a b f; exact eq_of_heq (h₁ f)
  subst hm₁
  have hm₂ : @m₂ = @m₂' := by
    funext a b f g α; exact eq_of_heq (h₂ α)
  subst hm₂
  have hm₃ : @m₃ = @m₃' := by
    funext a b f g α β Φ; exact eq_of_heq (h₃ Φ)
  subst hm₃
  rfl

private theorem sgf_map₁_heq {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a₁ a₂ b₁ b₂ : G.Obj} {f₁ : G.Hom₁ a₁ b₁} {f₂ : G.Hom₁ a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) :
    HEq (F.map₁ f₁) (F.map₁ f₂) := by
  subst ha; subst hb; cases hf; exact HEq.rfl

private theorem sgf_map₂_heq {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a₁ a₂ b₁ b₂ : G.Obj} {f₁ g₁ : G.Hom₁ a₁ b₁} {f₂ g₂ : G.Hom₁ a₂ b₂}
    {α₁ : G.Hom₂ f₁ g₁} {α₂ : G.Hom₂ f₂ g₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hα : HEq α₁ α₂) :
    HEq (F.map₂ α₁) (F.map₂ α₂) := by
  subst ha; subst hb; cases hf; cases hg; cases hα; exact HEq.rfl

private theorem sgf_map₃_heq {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a₁ a₂ b₁ b₂ : G.Obj} {f₁ g₁ : G.Hom₁ a₁ b₁} {f₂ g₂ : G.Hom₁ a₂ b₂}
    {α₁ β₁ : G.Hom₂ f₁ g₁} {α₂ β₂ : G.Hom₂ f₂ g₂}
    {Φ₁ : G.Hom₃ α₁ β₁} {Φ₂ : G.Hom₃ α₂ β₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) (hΦ : HEq Φ₁ Φ₂) :
    HEq (F.map₃ Φ₁) (F.map₃ Φ₂) := by
  subst ha; subst hb; cases hf; cases hg; cases hα; cases hβ; cases hΦ; exact HEq.rfl

private theorem pb_hom1_heq {Δ Γ : GrayCategory} {σ : StrictGrayFunctor Δ Γ} {A : GrayDisplay Γ}
    {x₁ x₂ y₁ y₂ : PullbackGray.Obj σ A}
    {f₁ : (PullbackGray.homCore σ A x₁ y₁).Obj} {f₂ : (PullbackGray.homCore σ A x₂ y₂).Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h1 : HEq f₁.1.1 f₂.1.1) (h2 : HEq f₁.1.2 f₂.1.2) :
    HEq f₁ f₂ := by
  subst hx; subst hy
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h1) (eq_of_heq h2)))

private theorem pb_hom2_heq {Δ Γ : GrayCategory} {σ : StrictGrayFunctor Δ Γ} {A : GrayDisplay Γ}
    {x₁ x₂ y₁ y₂ : PullbackGray.Obj σ A}
    {f₁ g₁ : (PullbackGray.homCore σ A x₁ y₁).Obj} {f₂ g₂ : (PullbackGray.homCore σ A x₂ y₂).Obj}
    {α₁ : (PullbackGray.homCore σ A x₁ y₁).Hom f₁ g₁} {α₂ : (PullbackGray.homCore σ A x₂ y₂).Hom f₂ g₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (h1 : HEq α₁.1.1 α₂.1.1) (h2 : HEq α₁.1.2 α₂.1.2) :
    HEq α₁ α₂ := by
  subst hx; subst hy; cases hf; cases hg
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h1) (eq_of_heq h2)))

private theorem pb_hom3_heq {Δ Γ : GrayCategory} {σ : StrictGrayFunctor Δ Γ} {A : GrayDisplay Γ}
    {x₁ x₂ y₁ y₂ : PullbackGray.Obj σ A}
    {f₁ g₁ : (PullbackGray.homCore σ A x₁ y₁).Obj} {f₂ g₂ : (PullbackGray.homCore σ A x₂ y₂).Obj}
    {α₁ β₁ : (PullbackGray.homCore σ A x₁ y₁).Hom f₁ g₁} {α₂ β₂ : (PullbackGray.homCore σ A x₂ y₂).Hom f₂ g₂}
    {Φ₁ : (PullbackGray.homCore σ A x₁ y₁).Hom2 α₁ β₁} {Φ₂ : (PullbackGray.homCore σ A x₂ y₂).Hom2 α₂ β₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    (h1 : HEq Φ₁.1.1 Φ₂.1.1) (h2 : HEq Φ₁.1.2 Φ₂.1.2) :
    HEq Φ₁ Φ₂ := by
  subst hx; subst hy; cases hf; cases hg; cases hα; cases hβ
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h1) (eq_of_heq h2)))

/-- A strict isomorphism of `GrayCategory` objects (`G ≅ H`). -/
structure StrictGrayIso (G H : GrayCategory) where
  toFun : StrictGrayFunctor G H
  invFun : StrictGrayFunctor H G
  inv_to : StrictGrayFunctor.comp invFun toFun = StrictGrayFunctor.id G
  to_inv : StrictGrayFunctor.comp toFun invFun = StrictGrayFunctor.id H

/-- **Pullback Identity Coherence (`A[id] ≅ A`):**
Pulling back `A : GrayDisplay Γ` along `StrictGrayFunctor.id Γ` is canonically
isomorphic to `A.total` over `Γ`. -/
def PullbackGray.idIso {Γ : GrayCategory} (A : GrayDisplay Γ) :
    StrictGrayIso (A.pullback (StrictGrayFunctor.id Γ)).total A.total where
  toFun := PullbackGray.snd (StrictGrayFunctor.id Γ) A
  invFun := PullbackGray.pair A.proj (StrictGrayFunctor.id A.total) (by
    rw [StrictGrayFunctor.id_comp, StrictGrayFunctor.comp_id])
  to_inv := StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  inv_to := by
    have h0 : ∀ x : PullbackGray.Obj (StrictGrayFunctor.id Γ) A,
        (⟨(A.proj.map₀ x.1.2, x.1.2), rfl⟩ : PullbackGray.Obj (StrictGrayFunctor.id Γ) A) = x :=
      fun x => Subtype.ext (Prod.ext x.2.symm rfl)
    have h1 : ∀ {x y} (f : (PullbackGray.homCore (StrictGrayFunctor.id Γ) A x y).Obj),
        HEq (⟨(A.proj.map₁ f.1.2, f.1.2), HEq.rfl⟩ :
              (PullbackGray.homCore (StrictGrayFunctor.id Γ) A
                ⟨(A.proj.map₀ x.1.2, x.1.2), rfl⟩ ⟨(A.proj.map₀ y.1.2, y.1.2), rfl⟩).Obj) f :=
      fun f => pb_hom1_heq (h0 _) (h0 _) f.2.symm HEq.rfl
    have h2 : ∀ {x y} {f g : (PullbackGray.homCore (StrictGrayFunctor.id Γ) A x y).Obj}
        (α : (PullbackGray.homCore (StrictGrayFunctor.id Γ) A x y).Hom f g),
        HEq (⟨(A.proj.map₂ α.1.2, α.1.2), HEq.rfl⟩ :
              (PullbackGray.homCore (StrictGrayFunctor.id Γ) A
                ⟨(A.proj.map₀ x.1.2, x.1.2), rfl⟩ ⟨(A.proj.map₀ y.1.2, y.1.2), rfl⟩).Hom
                ⟨(A.proj.map₁ f.1.2, f.1.2), HEq.rfl⟩ ⟨(A.proj.map₁ g.1.2, g.1.2), HEq.rfl⟩) α :=
      fun α => pb_hom2_heq (h0 _) (h0 _) (h1 _) (h1 _) α.2.symm HEq.rfl
    exact StrictGrayFunctor.ext h0 h1 h2
      (fun Φ => pb_hom3_heq (h0 _) (h0 _) (h1 _) (h1 _) (h2 _) (h2 _) Φ.2.symm HEq.rfl)

private def PullbackGray.compIsoTo {E Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (A : GrayDisplay Γ) :
    StrictGrayFunctor (A.pullback (StrictGrayFunctor.comp σ τ)).total
                      ((A.pullback σ).pullback τ).total :=
  PullbackGray.pair
    (PullbackGray.fst (StrictGrayFunctor.comp σ τ) A)
    (PullbackGray.pair
      (StrictGrayFunctor.comp τ (PullbackGray.fst (StrictGrayFunctor.comp σ τ) A))
      (PullbackGray.snd (StrictGrayFunctor.comp σ τ) A)
      (StrictGrayFunctor.ext (fun x => x.2) (fun f => f.2) (fun α => α.2) (fun Φ => Φ.2)))
    (StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl))

private def PullbackGray.compIsoInv {E Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (A : GrayDisplay Γ) :
    StrictGrayFunctor ((A.pullback σ).pullback τ).total
                      (A.pullback (StrictGrayFunctor.comp σ τ)).total :=
  PullbackGray.pair
    (PullbackGray.fst τ (A.pullback σ))
    (StrictGrayFunctor.comp (PullbackGray.snd σ A) (PullbackGray.snd τ (A.pullback σ)))
    (StrictGrayFunctor.ext
      (fun x => (congrArg σ.map₀ x.2).trans x.1.2.2)
      (fun {x y} f => (sgf_map₁_heq σ x.2 y.2 f.2).trans f.1.2.2)
      (fun {x y f g} α => (sgf_map₂_heq σ x.2 y.2 f.2 g.2 α.2).trans α.1.2.2)
      (fun {x y f g α β} Φ => (sgf_map₃_heq σ x.2 y.2 f.2 g.2 α.2 β.2 Φ.2).trans Φ.1.2.2))

/-- **Pullback Composition Coherence (`A[σ ∘ τ] ≅ A[σ][τ]`):**
Pulling back `A : GrayDisplay Γ` along `σ ∘ τ` is canonically isomorphic to
iterated pullback `(A.pullback σ).pullback τ`. -/
def PullbackGray.compIso {E Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (A : GrayDisplay Γ) :
    StrictGrayIso (A.pullback (StrictGrayFunctor.comp σ τ)).total
                  ((A.pullback σ).pullback τ).total where
  toFun := PullbackGray.compIsoTo σ τ A
  invFun := PullbackGray.compIsoInv σ τ A
  inv_to := StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  to_inv := by
    have h0_in : ∀ x : PullbackGray.Obj τ (A.pullback σ),
        (⟨(τ.map₀ x.1.1, x.1.2.1.2), (congrArg σ.map₀ x.2).trans x.1.2.2⟩ :
          PullbackGray.Obj σ A) = x.1.2 :=
      fun x => Subtype.ext (Prod.ext x.2 rfl)
    have h0 : ∀ x : PullbackGray.Obj τ (A.pullback σ),
        (PullbackGray.compIsoTo σ τ A).map₀ ((PullbackGray.compIsoInv σ τ A).map₀ x) = x :=
      fun x => Subtype.ext (Prod.ext rfl (h0_in x))
    have h1_in : ∀ {x y} (f : (PullbackGray.homCore τ (A.pullback σ) x y).Obj),
        HEq ((PullbackGray.compIsoTo σ τ A).map₁ ((PullbackGray.compIsoInv σ τ A).map₁ f)).1.2
            f.1.2 :=
      fun f => pb_hom1_heq (h0_in _) (h0_in _) f.2 HEq.rfl
    have h1 : ∀ {x y} (f : (PullbackGray.homCore τ (A.pullback σ) x y).Obj),
        HEq ((PullbackGray.compIsoTo σ τ A).map₁ ((PullbackGray.compIsoInv σ τ A).map₁ f)) f :=
      fun f => pb_hom1_heq (h0 _) (h0 _) HEq.rfl (h1_in f)
    have h2_in : ∀ {x y} {f g : (PullbackGray.homCore τ (A.pullback σ) x y).Obj}
        (α : (PullbackGray.homCore τ (A.pullback σ) x y).Hom f g),
        HEq ((PullbackGray.compIsoTo σ τ A).map₂ ((PullbackGray.compIsoInv σ τ A).map₂ α)).1.2
            α.1.2 :=
      fun α => pb_hom2_heq (h0_in _) (h0_in _) (h1_in _) (h1_in _) α.2 HEq.rfl
    have h2 : ∀ {x y} {f g : (PullbackGray.homCore τ (A.pullback σ) x y).Obj}
        (α : (PullbackGray.homCore τ (A.pullback σ) x y).Hom f g),
        HEq ((PullbackGray.compIsoTo σ τ A).map₂ ((PullbackGray.compIsoInv σ τ A).map₂ α)) α :=
      fun α => pb_hom2_heq (h0 _) (h0 _) (h1 _) (h1 _) HEq.rfl (h2_in α)
    have h3_in : ∀ {x y} {f g : (PullbackGray.homCore τ (A.pullback σ) x y).Obj}
        {α β : (PullbackGray.homCore τ (A.pullback σ) x y).Hom f g}
        (Φ : (PullbackGray.homCore τ (A.pullback σ) x y).Hom2 α β),
        HEq ((PullbackGray.compIsoTo σ τ A).map₃ ((PullbackGray.compIsoInv σ τ A).map₃ Φ)).1.2
            Φ.1.2 :=
      fun Φ => pb_hom3_heq (h0_in _) (h0_in _) (h1_in _) (h1_in _) (h2_in _) (h2_in _) Φ.2 HEq.rfl
    exact StrictGrayFunctor.ext h0 h1 h2
      (fun Φ => pb_hom3_heq (h0 _) (h0 _) (h1 _) (h1 _) (h2 _) (h2 _) HEq.rfl (h3_in Φ))

/-- **Projection Compatibility for `PullbackGray.idIso.toFun`:**
`A.proj ∘ (idIso A).toFun = (A.pullback id).proj`. -/
theorem PullbackGray.idIso_to_proj {Γ : GrayCategory} (A : GrayDisplay Γ) :
    StrictGrayFunctor.comp A.proj (PullbackGray.idIso A).toFun =
      (A.pullback (StrictGrayFunctor.id Γ)).proj :=
  StrictGrayFunctor.ext
    (fun x => x.2.symm)
    (fun f => f.2.symm)
    (fun α => α.2.symm)
    (fun Φ => Φ.2.symm)

/-- **Projection Compatibility for `PullbackGray.idIso.invFun`:**
`(A.pullback id).proj ∘ (idIso A).invFun = A.proj`. -/
theorem PullbackGray.idIso_inv_proj {Γ : GrayCategory} (A : GrayDisplay Γ) :
    StrictGrayFunctor.comp (A.pullback (StrictGrayFunctor.id Γ)).proj
      (PullbackGray.idIso A).invFun = A.proj :=
  StrictGrayFunctor.ext
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Projection Compatibility for `PullbackGray.compIso.toFun`:**
`((A.pullback σ).pullback τ).proj ∘ (compIso σ τ A).toFun = (A.pullback (σ ∘ τ)).proj`. -/
theorem PullbackGray.compIso_to_proj {E Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (A : GrayDisplay Γ) :
    StrictGrayFunctor.comp ((A.pullback σ).pullback τ).proj
      (PullbackGray.compIso σ τ A).toFun =
    (A.pullback (StrictGrayFunctor.comp σ τ)).proj :=
  StrictGrayFunctor.ext
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Projection Compatibility for `PullbackGray.compIso.invFun`:**
`(A.pullback (σ ∘ τ)).proj ∘ (compIso σ τ A).invFun = ((A.pullback σ).pullback τ).proj`. -/
theorem PullbackGray.compIso_inv_proj {E Δ Γ : GrayCategory}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (A : GrayDisplay Γ) :
    StrictGrayFunctor.comp (A.pullback (StrictGrayFunctor.comp σ τ)).proj
      (PullbackGray.compIso σ τ A).invFun =
    ((A.pullback σ).pullback τ).proj :=
  StrictGrayFunctor.ext
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **CwF Term Substitution Identity Coherence (`idIso ∘ t[id] = t`):**
Reindexing a section `t : GraySection Γ A` along `id Γ` and transporting along
`PullbackGray.idIso A` recovers `t.toFunctor` strictly. -/
theorem GraySection.subst_id {Γ : GrayCategory} {A : GrayDisplay Γ}
    (t : GraySection Γ A) :
    StrictGrayFunctor.comp (PullbackGray.idIso A).toFun
      (GraySection.subst (StrictGrayFunctor.id Γ) t).toFunctor =
    t.toFunctor :=
  StrictGrayFunctor.ext
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Inverse Term Substitution Identity Coherence (`idIso⁻¹ ∘ t = t[id]`):** -/
theorem GraySection.subst_id_inv {Γ : GrayCategory} {A : GrayDisplay Γ}
    (t : GraySection Γ A) :
    StrictGrayFunctor.comp (PullbackGray.idIso A).invFun t.toFunctor =
    (GraySection.subst (StrictGrayFunctor.id Γ) t).toFunctor := by
  rw [← GraySection.subst_id t, ← StrictGrayFunctor.comp_assoc,
      (PullbackGray.idIso A).inv_to, StrictGrayFunctor.id_comp]

/-- **CwF Term Substitution Composition Coherence (`compIso ∘ t[σ ∘ τ] = t[σ][τ]`):**
Reindexing a section `t : GraySection Γ A` along `σ ∘ τ` and transporting along
`PullbackGray.compIso σ τ A` strictly equals iterated substitution `(t[σ])[τ]`. -/
theorem GraySection.subst_comp {E Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (t : GraySection Γ A) :
    StrictGrayFunctor.comp (PullbackGray.compIso σ τ A).toFun
      (GraySection.subst (StrictGrayFunctor.comp σ τ) t).toFunctor =
    (GraySection.subst τ (GraySection.subst σ t)).toFunctor :=
  StrictGrayFunctor.ext
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Inverse Term Substitution Composition Coherence (`compIso⁻¹ ∘ t[σ][τ] = t[σ ∘ τ]`):** -/
theorem GraySection.subst_comp_inv {E Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (t : GraySection Γ A) :
    StrictGrayFunctor.comp (PullbackGray.compIso σ τ A).invFun
      (GraySection.subst τ (GraySection.subst σ t)).toFunctor =
    (GraySection.subst (StrictGrayFunctor.comp σ τ) t).toFunctor := by
  rw [← GraySection.subst_comp σ τ t, ← StrictGrayFunctor.comp_assoc,
      (PullbackGray.compIso σ τ A).inv_to, StrictGrayFunctor.id_comp]

/-- Transport a section `Γ ⊢ s : A[id]` across `PullbackGray.idIso A` to `Γ ⊢ _ : A`. -/
def GraySection.transportIdIso {Γ : GrayCategory} {A : GrayDisplay Γ}
    (s : GraySection Γ (A.pullback (StrictGrayFunctor.id Γ))) : GraySection Γ A where
  toFunctor := StrictGrayFunctor.comp (PullbackGray.idIso A).toFun s.toFunctor
  section_law := by
    rw [← StrictGrayFunctor.comp_assoc, PullbackGray.idIso_to_proj A, s.section_law]

/-- **Section-Level Identity Coherence:** `transportIdIso (t[id]) = t`. -/
theorem GraySection.transportIdIso_subst {Γ : GrayCategory} {A : GrayDisplay Γ}
    (t : GraySection Γ A) :
    GraySection.transportIdIso (GraySection.subst (StrictGrayFunctor.id Γ) t) = t :=
  GraySection.ext (GraySection.subst_id t)

/-- Transport a section `E ⊢ s : A[σ ∘ τ]` across `PullbackGray.compIso σ τ A` to `E ⊢ _ : A[σ][τ]`. -/
def GraySection.transportCompIso {E Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ)
    (s : GraySection E (A.pullback (StrictGrayFunctor.comp σ τ))) :
    GraySection E ((A.pullback σ).pullback τ) where
  toFunctor := StrictGrayFunctor.comp (PullbackGray.compIso σ τ A).toFun s.toFunctor
  section_law := by
    rw [← StrictGrayFunctor.comp_assoc, PullbackGray.compIso_to_proj σ τ A, s.section_law]

/-- **Section-Level Composition Coherence:** `transportCompIso σ τ (t[σ ∘ τ]) = (t[σ])[τ]`. -/
theorem GraySection.transportCompIso_subst {E Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (τ : StrictGrayFunctor E Δ) (t : GraySection Γ A) :
    GraySection.transportCompIso σ τ (GraySection.subst (StrictGrayFunctor.comp σ τ) t) =
      GraySection.subst τ (GraySection.subst σ t) :=
  GraySection.ext (GraySection.subst_comp σ τ t)

/-! ## 5. Dependent Σ-Types (`SigmaGray A B`) with Exact β/η Laws -/

/-- **Dependent Σ-Type (`Σ (x : A), B x`)** in the display-map / pseudo-CwF model:
Given `Γ ⊢ A type` and `Γ.A ⊢ B type`, the total space of `SigmaGray A B` is
`B.total` (a genuine `GrayCategory`, hence a full weak `GPSTricategory`) projecting
strictly onto `Γ` via `A.proj ∘ B.proj`. -/
abbrev SigmaGray {Γ : GrayCategory} (A : GrayDisplay Γ)
    (B : GrayDisplay A.total) : GrayDisplay Γ where
  total := B.total
  proj := StrictGrayFunctor.comp A.proj B.proj

/-- A dependent second component `Γ ⊢ s : B[t]` lying strictly over `t : GraySection Γ A`. -/
structure DependentSection {Γ : GrayCategory} {A : GrayDisplay Γ}
    (B : GrayDisplay A.total) (t : GraySection Γ A) where
  toFunctor : StrictGrayFunctor Γ B.total
  over_section : StrictGrayFunctor.comp B.proj toFunctor = t.toFunctor

namespace DependentSection

theorem ext {Γ : GrayCategory} {A : GrayDisplay Γ}
    {B : GrayDisplay A.total} {t : GraySection Γ A}
    {s₁ s₂ : DependentSection B t} (h : s₁.toFunctor = s₂.toFunctor) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only at h; subst h; rfl

end DependentSection

namespace SigmaGray

/-- **Σ-Introduction (`pair`):** Pair `Γ ⊢ t : A` and `Γ ⊢ s : B[t]` into `Γ ⊢ ⟨t, s⟩ : Σ A B`. -/
def pair {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (t : GraySection Γ A) (s : DependentSection B t) :
    GraySection Γ (SigmaGray A B) where
  toFunctor := s.toFunctor
  section_law := by
    change StrictGrayFunctor.comp (StrictGrayFunctor.comp A.proj B.proj) s.toFunctor =
      StrictGrayFunctor.id Γ
    rw [StrictGrayFunctor.comp_assoc, s.over_section, t.section_law]

/-- **Σ-Elimination (`fst`):** First projection `Γ ⊢ fst p : A`. -/
def fst {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (p : GraySection Γ (SigmaGray A B)) : GraySection Γ A where
  toFunctor := StrictGrayFunctor.comp B.proj p.toFunctor
  section_law := by
    rw [← StrictGrayFunctor.comp_assoc]
    exact p.section_law

/-- **Σ-Elimination (`snd`):** Second projection `Γ ⊢ snd p : B[fst p]`. -/
def snd {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (p : GraySection Γ (SigmaGray A B)) : DependentSection B (fst p) where
  toFunctor := p.toFunctor
  over_section := rfl

/-- **Σ-β₁ Law:** `fst (pair t s) = t` (exact definitional-level equality). -/
theorem beta₁ {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (t : GraySection Γ A) (s : DependentSection B t) :
    fst (pair t s) = t :=
  GraySection.ext s.over_section

/-- **Σ-β₂ Law:** `snd (pair t s) ≍ s` (exact heterogeneous equality over `beta₁`). -/
theorem beta₂ {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (t : GraySection Γ A) (s : DependentSection B t) :
    HEq (snd (pair t s)) s := by
  cases s with | mk f hf =>
  cases t with | mk tf htf =>
  simp only [pair, fst, snd] at hf ⊢
  subst hf
  rfl

/-- **Σ-η Law:** `pair (fst p) (snd p) = p` (definitional `rfl`!). -/
theorem eta {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (p : GraySection Γ (SigmaGray A B)) :
    pair (fst p) (snd p) = p :=
  GraySection.ext rfl

end SigmaGray

/-! ## 6. External Type-Valued Directed Globular Hom Families (`GlobularHom₁/₂/₃`) -/

/-- **External Type-Valued Directed 1-Cell Family** `GlobularHom₁ t u a`:
directed vertical 1-cells in `A.total` from `t(a)` to `u(a)` lying over `Γ.id₁ a`.
(Parameterized in Lean's `Type` rather than as a `GrayDisplay Γ` object.) -/
structure GlobularHom₁ {Γ : GrayCategory} {A : GrayDisplay Γ}
    (t u : GraySection Γ A) (a : Γ.Obj) where
  cell : A.total.Hom₁ (t.toFunctor.map₀ a) (u.toFunctor.map₀ a)
  over_id : HEq (A.proj.map₁ cell) (Γ.id₁ a)

/-- **External Type-Valued Directed 2-Cell Family** `GlobularHom₂ p q` between
parallel vertical 1-cells `p, q : GlobularHom₁ t u a`, lying over `(Γ.hom a a).id₁ (Γ.id₁ a)`. -/
structure GlobularHom₂ {Γ : GrayCategory} {A : GrayDisplay Γ}
    {t u : GraySection Γ A} {a : Γ.Obj} (p q : GlobularHom₁ t u a) where
  cell : A.total.Hom₂ p.cell q.cell
  over_id : HEq (A.proj.map₂ cell) ((Γ.hom a a).id₁ (Γ.id₁ a))

/-- **External Type-Valued Directed 3-Cell Family** `GlobularHom₃ α β` between
parallel vertical 2-cells `α, β : GlobularHom₂ p q`, lying over `(Γ.hom a a).id₂ ((Γ.hom a a).id₁ (Γ.id₁ a))`. -/
structure GlobularHom₃ {Γ : GrayCategory} {A : GrayDisplay Γ}
    {t u : GraySection Γ A} {a : Γ.Obj} {p q : GlobularHom₁ t u a}
    (α β : GlobularHom₂ p q) where
  cell : A.total.Hom₃ α.cell β.cell
  over_id : HEq (A.proj.map₃ cell) ((Γ.hom a a).id₂ ((Γ.hom a a).id₁ (Γ.id₁ a)))

end TriDHTT
