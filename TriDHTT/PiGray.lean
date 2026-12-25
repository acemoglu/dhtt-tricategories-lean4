/-
  TriDHTT — Indexed Dependent Products (`GrayPi`) & Curried Sections (`PiSection`)
  Formalises:
    1. Obstruction D2 (`obstruction_D2_non_trivial_interchanger`): In
       `dhttGrayCategory dirOddComputad.toComputad3`, the Gray interchanger
       `Σ_{β,α}` cannot equal any even-sign 3-cell (proved via the Koszul sign
       functor `superFunctor`, `-1 ≠ +1`).
    2. `Strict2Cat.pi` and `GrayPi`: Pointwise dependent product `Π (i : I), B i`
       of Gray-categories over a discrete index type `I : Type` (yielding a weak
       `GPSTricategory` via `toGPSTricategory`), with exact `lam`, `eval`, `beta`, `eta`.
    3. `PiSection Γ A B`: Curried section wrapper around `GraySection A.total B`
       (not a representable `GrayDisplay Γ` Π-type former, reflecting that `Gray`
       is Gray-tensor monoidal closed rather than locally cartesian closed), plus
       the `SigmaNatMod` specification structure for Σ-natural 2-cell modifications.
    4. Preservation of Koszul non-degeneracy (`-1 ≠ +1`) under indexed `GrayPi`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.DirectedFibration
import TriDHTT.SuperGray

namespace TriDHTT

/-! ## 1. Obstruction D2: Non-Triviality of the Gray Interchanger via Koszul Signs -/

/-- **Obstruction D2 (Koszul Non-Triviality of `Σ_{β,α}`):**
In `dhttGrayCategory dirOddComputad.toComputad3`, the Gray interchanger `Σ_{β,α}`
evaluates to Koszul sign `-1` under `superFunctor` and therefore cannot equal any
even-sign 3-cell `Φ`. This is the concrete obstruction preventing strict 2-cell
interchange in non-strict Gray-categories (and motivating Gray-tensor closedness
rather than local Cartesian closedness). -/
theorem obstruction_D2_non_trivial_interchanger
    (Φ : (dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3).Hom₃
      ((dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3).interSrc
        NonDegeneracy.dirBeta NonDegeneracy.dirAlpha)
      ((dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3).interTgt
        NonDegeneracy.dirBeta NonDegeneracy.dirAlpha))
    (heven : SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃ Φ) = false) :
    (dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3).inter
      NonDegeneracy.dirBeta NonDegeneracy.dirAlpha ≠ Φ :=
  NonDegeneracy.dirOdd_inter_ne_even Φ heven

/-! ## 2. Dependent Product Strict 2-Category (`Strict2Cat.pi`) -/

/-- Pointwise dependent product `Π (i : I), K i` of strict 2-categories. -/
abbrev Strict2Cat.piCore (I : Type) (K : I → Strict2Cat) : Strict2CatCore where
  Obj := (i : I) → (K i).Obj
  Hom f g := (i : I) → (K i).Hom (f i) (g i)
  Hom2 α β := (i : I) → (K i).Hom2 (α i) (β i)
  id₁ f i := (K i).id₁ (f i)
  comp₁ β α i := (K i).comp₁ (β i) (α i)
  id_comp₁ α := funext fun i => (K i).id_comp₁ (α i)
  comp₁_id α := funext fun i => (K i).comp₁_id (α i)
  assoc₁ γ β α := funext fun i => (K i).assoc₁ (γ i) (β i) (α i)
  id₂ α i := (K i).id₂ (α i)
  vcomp Ψ Φ i := (K i).vcomp (Ψ i) (Φ i)
  id_vcomp Φ := funext fun i => (K i).id_vcomp (Φ i)
  vcomp_id Φ := funext fun i => (K i).vcomp_id (Φ i)
  vcomp_assoc Θ Ψ Φ := funext fun i => (K i).vcomp_assoc (Θ i) (Ψ i) (Φ i)
  hcomp Ψ Φ i := (K i).hcomp (Ψ i) (Φ i)
  hcomp_id β α := funext fun i => (K i).hcomp_id (β i) (α i)
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := funext fun i => (K i).interchange (Ψ₂ i) (Ψ₁ i) (Φ₂ i) (Φ₁ i)

private theorem piCore_eqToHom₁_app (I : Type) (K : I → Strict2Cat)
    {f g : (Strict2Cat.piCore I K).Obj} (h : f = g) (i : I) :
    (Strict2Cat.piCore I K).eqToHom₁ h i = (K i).eqToHom₁ (congrFun h i) := by
  cases h; rfl

private theorem piCore_eqToHom₂_app (I : Type) (K : I → Strict2Cat)
    {f g : (Strict2Cat.piCore I K).Obj}
    {α β : (Strict2Cat.piCore I K).Hom f g} (h : α = β) (i : I) :
    (Strict2Cat.piCore I K).eqToHom₂ h i = (K i).eqToHom₂ (congrFun h i) := by
  cases h; rfl

/-- Full dependent product `Π (i : I), K i` of strict 2-categories. -/
abbrev Strict2Cat.pi (I : Type) (K : I → Strict2Cat) : Strict2Cat where
  toStrict2CatCore := Strict2Cat.piCore I K
  id_hcomp Φ := funext fun i => by
    change (K i).vcomp ((Strict2Cat.piCore I K).eqToHom₂ _ i) _ =
           (K i).vcomp _ ((Strict2Cat.piCore I K).eqToHom₂ _ i)
    rw [piCore_eqToHom₂_app, piCore_eqToHom₂_app]
    exact (K i).id_hcomp (Φ i)
  hcomp_id_right Φ := funext fun i => by
    change (K i).vcomp ((Strict2Cat.piCore I K).eqToHom₂ _ i) _ =
           (K i).vcomp _ ((Strict2Cat.piCore I K).eqToHom₂ _ i)
    rw [piCore_eqToHom₂_app, piCore_eqToHom₂_app]
    exact (K i).hcomp_id_right (Φ i)
  hcomp_assoc Θ Ψ Φ := funext fun i => by
    change (K i).vcomp ((Strict2Cat.piCore I K).eqToHom₂ _ i) _ =
           (K i).vcomp _ ((Strict2Cat.piCore I K).eqToHom₂ _ i)
    rw [piCore_eqToHom₂_app, piCore_eqToHom₂_app]
    exact (K i).hcomp_assoc (Θ i) (Ψ i) (Φ i)

private theorem pi_eqToHom₁_app (I : Type) (K : I → Strict2Cat)
    {f g : (Strict2Cat.pi I K).Obj} (h : f = g) (i : I) :
    (Strict2Cat.pi I K).eqToHom₁ h i = (K i).eqToHom₁ (congrFun h i) := by
  cases h; rfl

private theorem pi_eqToHom₂_app (I : Type) (K : I → Strict2Cat)
    {f g : (Strict2Cat.pi I K).Obj}
    {α β : (Strict2Cat.pi I K).Hom f g} (h : α = β) (i : I) :
    (Strict2Cat.pi I K).eqToHom₂ h i = (K i).eqToHom₂ (congrFun h i) := by
  cases h; rfl

private theorem pi_whiskerL_app (I : Type) (K : I → Strict2Cat)
    {f g h : (Strict2Cat.pi I K).Obj}
    (β : (Strict2Cat.pi I K).Hom g h)
    {α₁ α₂ : (Strict2Cat.pi I K).Hom f g}
    (Φ : (Strict2Cat.pi I K).Hom2 α₁ α₂) (i : I) :
    (Strict2Cat.pi I K).whiskerL β Φ i = (K i).whiskerL (β i) (Φ i) := rfl

private theorem pi_whiskerR_app (I : Type) (K : I → Strict2Cat)
    {f g h : (Strict2Cat.pi I K).Obj}
    {β₁ β₂ : (Strict2Cat.pi I K).Hom g h}
    (Ψ : (Strict2Cat.pi I K).Hom2 β₁ β₂)
    (α : (Strict2Cat.pi I K).Hom f g) (i : I) :
    (Strict2Cat.pi I K).whiskerR Ψ α i = (K i).whiskerR (Ψ i) (α i) := rfl

private theorem pi_nat_square_congr (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {q₁ q₂ : K.Hom x₂ y₂} {p₁ p₂ : K.Hom x₁ y₁}
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {Ψ : K.Hom2 B₁ B₂}
    {h1 : K.comp₁ q₁ A₁ = K.comp₁ B₁ p₁} {h2 : K.comp₁ q₁ A₂ = K.comp₁ B₂ p₁}
    {h1' : K.comp₁ q₂ A₁ = K.comp₁ B₁ p₂} {h2' : K.comp₁ q₂ A₂ = K.comp₁ B₂ p₂}
    (h : K.vcomp (K.eqToHom₂ h2') (K.whiskerL q₂ Φ) = K.vcomp (K.whiskerR Ψ p₂) (K.eqToHom₂ h1')) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL q₁ Φ) = K.vcomp (K.whiskerR Ψ p₁) (K.eqToHom₂ h1) := by
  cases hq; cases hp; exact h

/-! ## 3. Dependent Product Gray-Category (`GrayPi`) & GPS Tricategory -/

/-- Underlying `GrayCore` of the dependent product `Π (i : I), B i`. -/
abbrev GrayCategory.piCore (I : Type) (B : I → GrayCategory) : GrayCore where
  Obj := (i : I) → (B i).Obj
  hom a b := Strict2Cat.pi I (fun i => (B i).hom (a i) (b i))
  id₁ a i := (B i).id₁ (a i)
  comp₁ g f i := (B i).comp₁ (g i) (f i)
  id_comp₁ f := funext fun i => (B i).id_comp₁ (f i)
  comp₁_id f := funext fun i => (B i).comp₁_id (f i)
  assoc₁ h g f := funext fun i => (B i).assoc₁ (h i) (g i) (f i)
  whiskerL₂ {_ _ _} g {_ _} α i := (B i).whiskerL₂ (g i) (α i)
  whiskerR₂ {_ _ _ _ _} β f i := (B i).whiskerR₂ (β i) (f i)
  whiskerL₃ {_ _ _} g {_ _ _ _} Φ i := (B i).whiskerL₃ (g i) (Φ i)
  whiskerR₃ {_ _ _ _ _ _ _} Ψ f i := (B i).whiskerR₃ (Ψ i) (f i)
  whiskerL₂_id {_ _ _} g f := funext fun i => (B i).whiskerL₂_id (g i) (f i)
  whiskerL₂_comp {_ _ _} g {_ _ _} α₂ α₁ := funext fun i => (B i).whiskerL₂_comp (g i) (α₂ i) (α₁ i)
  whiskerL₃_id {_ _ _} g {_ _} α := funext fun i => (B i).whiskerL₃_id (g i) (α i)
  whiskerL₃_vcomp {_ _ _} g {_ _ _ _ _} Φ₂ Φ₁ := funext fun i => (B i).whiskerL₃_vcomp (g i) (Φ₂ i) (Φ₁ i)
  whiskerL₃_hcomp {_ _ _} g {_ _ _ _ _ _ _} Ψ Φ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_eqToHom₂_app]
    exact (B i).whiskerL₃_hcomp (g i) (Ψ i) (Φ i)
  whiskerR₂_id {_ _ _} g f := funext fun i => (B i).whiskerR₂_id (g i) (f i)
  whiskerR₂_comp {_ _ _ _ _ _} β₂ β₁ f := funext fun i => (B i).whiskerR₂_comp (β₂ i) (β₁ i) (f i)
  whiskerR₃_id {_ _ _ _ _} β f := funext fun i => (B i).whiskerR₃_id (β i) (f i)
  whiskerR₃_vcomp {_ _ _ _ _ _ _ _} Ψ₂ Ψ₁ f := funext fun i => (B i).whiskerR₃_vcomp (Ψ₂ i) (Ψ₁ i) (f i)
  whiskerR₃_hcomp {_ _ _ _ _ _ _ _ _ _} Ψ Φ f := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_eqToHom₂_app]
    exact (B i).whiskerR₃_hcomp (Ψ i) (Φ i) (f i)
  id_whiskerL₂ {_ _ _ _} α := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [pi_eqToHom₁_app]; exact (B i).id_whiskerL₂ (α i)
  whiskerR_id₂ {_ _ _ _} β := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [pi_eqToHom₁_app]; exact (B i).whiskerR_id₂ (β i)
  comp_whiskerL₂ {_ _ _ _} h g {_ _} α := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [pi_eqToHom₁_app]; exact (B i).comp_whiskerL₂ (h i) (g i) (α i)
  whiskerR_comp₂ {_ _ _ _ _ _} γ g f := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [pi_eqToHom₁_app]; exact (B i).whiskerR_comp₂ (γ i) (g i) (f i)
  whisker_mid₂ {_ _ _ _} h {_ _} β f := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [pi_eqToHom₁_app]; exact (B i).whisker_mid₂ (h i) (β i) (f i)
  id_whiskerL₃ {_ _ _ _ _ _} Φ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact pi_eqToHom₁_app I _ _ i
    · exact pi_eqToHom₁_app I _ _ i
    · exact (B i).id_whiskerL₃ (Φ i)
  whiskerR_id₃ {_ _ _ _ _ _} Ψ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact pi_eqToHom₁_app I _ _ i
    · exact pi_eqToHom₁_app I _ _ i
    · exact (B i).whiskerR_id₃ (Ψ i)
  comp_whiskerL₃ {_ _ _ _} h g {_ _ _ _} Φ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact pi_eqToHom₁_app I _ _ i
    · exact pi_eqToHom₁_app I _ _ i
    · exact (B i).comp_whiskerL₃ (h i) (g i) (Φ i)
  whiskerR_comp₃ {_ _ _ _ _ _ _ _} Θ g f := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact pi_eqToHom₁_app I _ _ i
    · exact pi_eqToHom₁_app I _ _ i
    · exact (B i).whiskerR_comp₃ (Θ i) (g i) (f i)
  whisker_mid₃ {_ _ _ _} h {_ _ _ _} Ψ f := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact pi_eqToHom₁_app I _ _ i
    · exact pi_eqToHom₁_app I _ _ i
    · exact (B i).whisker_mid₃ (h i) (Ψ i) (f i)

private theorem piCore_grayEqToHom₂_app (I : Type) (B : I → GrayCategory)
    {a b : (GrayCategory.piCore I B).Obj}
    {f g : (GrayCategory.piCore I B).Hom₁ a b} (h : f = g) (i : I) :
    (GrayCategory.piCore I B).eqToHom₂ h i = (B i).eqToHom₂ (congrFun h i) := by
  cases h; rfl

/-- **Dependent Product Gray-Category (`GrayPi I B`):**
For any index type `I` and family `B : I → GrayCategory`, the pointwise dependent
product `Π (i : I), B i` is a genuine `GrayCategory` with pointwise interchanger
`Σ_{β,α}(i) = Σ^{B i}_{β i, α i}` satisfying all nine axioms (G1)–(G9). -/
abbrev GrayPi (I : Type) (B : I → GrayCategory) : GrayCategory where
  toGrayCore := GrayCategory.piCore I B
  inter {_ _ _ _ _ _ _} β α i := (B i).inter (β i) (α i)
  interInv {_ _ _ _ _ _ _} β α i := (B i).interInv (β i) (α i)
  inter_inv_comp {_ _ _ _ _ _ _} β α := funext fun i => (B i).inter_inv_comp (β i) (α i)
  inter_comp_inv {_ _ _ _ _ _ _} β α := funext fun i => (B i).inter_comp_inv (β i) (α i)
  inter_natural {_ _ _ _ _ _ _ _ _ _ _} Ψ Φ := funext fun i => (B i).inter_natural (Ψ i) (Φ i)
  inter_id_left {_ _ _} g {_ _} α := funext fun i => by
    simp only [pi_eqToHom₂_app]; exact (B i).inter_id_left (g i) (α i)
  inter_id_right {_ _ _ _ _} β f := funext fun i => by
    simp only [pi_eqToHom₂_app]; exact (B i).inter_id_right (β i) (f i)
  inter_comp_left {_ _ _ _ _ _ _ _} β₂ β₁ α := funext fun i => by
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    exact (B i).inter_comp_left (β₂ i) (β₁ i) (α i)
  inter_comp_right {_ _ _ _ _ _ _ _} β α₂ α₁ := funext fun i => by
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    exact (B i).inter_comp_right (β i) (α₂ i) (α₁ i)
  inter_whiskerL {_ _ _ _} h {_ _ _ _} β α := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (B i).inter_whiskerL (h i) (β i) (α i)
  inter_whiskerR {_ _ _ _ _ _ _ _} β α e := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (B i).inter_whiskerR (β i) (α i) (e i)
  inter_whiskerMid {_ _ _ _ _ _} γ g {_ _} α := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (B i).inter_whiskerMid (γ i) (g i) (α i)

/-- **Theorem (Meta-Indexed Product is a Full Weak GPS Tricategory):**
`GrayPi I B` canonically instantiates a full weak `GPSTricategory`. -/
abbrev GrayPi.toGPSTricategory (I : Type) (B : I → GrayCategory) : GPSTricategory :=
  (GrayPi I B).toGPSTricategory

/-- Evaluation strict Gray-functor `eval i : GrayPi I B → B i`. -/
def GrayPi.eval {I : Type} {B : I → GrayCategory} (i : I) :
    StrictGrayFunctor (GrayPi I B) (B i) where
  map₀ f := f i
  map₁ f := f i
  map₂ α := α i
  map₃ Φ := Φ i
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := rfl
  map_whiskerL₂ {_ _ _} _ {_ _} α := by
    simp only [GrayCore.eqToHom₂_refl, ((B i).hom _ _).id_comp₁, ((B i).hom _ _).comp₁_id]
  map_whiskerR₂ {_ _ _ _ _} β _ := by
    simp only [GrayCore.eqToHom₂_refl, ((B i).hom _ _).id_comp₁, ((B i).hom _ _).comp₁_id]
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt := by
    have h := StrictGrayFunctor.id (B i) |>.map_inter (β i) (α i) hsrc htgt
    exact h
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} _ _ := by
    simp only [Strict2CatCore.eqToHom₂_refl, ((B i).hom _ _).id_vcomp, ((B i).hom _ _).vcomp_id]
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ :=
    (StrictGrayFunctor.id (B i)).map_whiskerL₃ (g i) (Φ i)
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f :=
    (StrictGrayFunctor.id (B i)).map_whiskerR₃ (Ψ i) (f i)

/-- **Universal λ-Abstraction into `GrayPi I B`:**
Any family of functors `F : (i : I) → StrictGrayFunctor Γ (B i)` packages into a
single functor `GrayPi.lam F : StrictGrayFunctor Γ (GrayPi I B)`. -/
def GrayPi.lam {Γ : GrayCategory} {I : Type} {B : I → GrayCategory}
    (F : (i : I) → StrictGrayFunctor Γ (B i)) :
    StrictGrayFunctor Γ (GrayPi I B) where
  map₀ a i := (F i).map₀ a
  map₁ f i := (F i).map₁ f
  map₂ α i := (F i).map₂ α
  map₃ Φ i := (F i).map₃ Φ
  map_id₁ a := funext fun i => (F i).map_id₁ a
  map_comp₁ g f := funext fun i => (F i).map_comp₁ g f
  map_id₂ f := funext fun i => (F i).map_id₂ f
  map_vcomp₂ α₂ α₁ := funext fun i => (F i).map_vcomp₂ α₂ α₁
  map_id₃ α := funext fun i => (F i).map_id₃ α
  map_vcomp₃ Φ₂ Φ₁ := funext fun i => (F i).map_vcomp₃ Φ₂ Φ₁
  map_whiskerL₂ {_ _ _} g {_ _} α := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [piCore_grayEqToHom₂_app]
    exact (F i).map_whiskerL₂ g α
  map_whiskerR₂ {_ _ _ _ _} β f := funext fun i => by
    change ((B i).hom _ _).comp₁ _ _ = ((B i).hom _ _).comp₁ _ _
    simp only [piCore_grayEqToHom₂_app]
    exact (F i).map_whiskerR₂ β f
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (F i).map_inter β α ((F i).toGrayFunctor.map_interSrc β α)
        ((F i).toGrayFunctor.map_interTgt β α)
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_eqToHom₂_app]
    exact (F i).map_hcomp₃ Ψ Φ
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (F i).map_whiskerL₃ g Φ
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f := funext fun i => by
    change ((B i).hom _ _).vcomp _ _ = ((B i).hom _ _).vcomp _ _
    simp only [pi_whiskerL_app, pi_whiskerR_app, pi_eqToHom₂_app]
    apply pi_nat_square_congr ((B i).hom _ _)
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact piCore_grayEqToHom₂_app I B _ i
    · exact (F i).map_whiskerR₃ Ψ f

/-- **GrayPi β-Law:** `eval i ∘ lam F = F i` (exact definitional `rfl`!). -/
theorem GrayPi.beta {Γ : GrayCategory} {I : Type} {B : I → GrayCategory}
    (F : (i : I) → StrictGrayFunctor Γ (B i)) (i : I) :
    StrictGrayFunctor.comp (GrayPi.eval i) (GrayPi.lam F) = F i :=
  rfl

/-- **GrayPi η-Law:** `lam (fun i => eval i ∘ H) = H` (exact!). -/
theorem GrayPi.eta {Γ : GrayCategory} {I : Type} {B : I → GrayCategory}
    (H : StrictGrayFunctor Γ (GrayPi I B)) :
    GrayPi.lam (fun i => StrictGrayFunctor.comp (GrayPi.eval i) H) = H := by
  cases H with | mk g _ _ _ =>
  cases g; rfl

/-! ## 4. Curried Section Wrapper (`PiSection Γ A B`) & Σ-Naturality Specification -/

/-- **Curried Section Wrapper `PiSection Γ A B`:**
Wraps `GraySection A.total B` with curried `lam`/`app` notation. This is not a
representable `GrayDisplay Γ` Π-type former (reflecting that `Gray` is Gray-tensor
monoidal closed rather than locally cartesian closed). -/
structure PiSection (Γ : GrayCategory) (A : GrayDisplay Γ) (B : GrayDisplay A.total) where
  body : GraySection A.total B

namespace PiSection

/-- **Curried section introduction (`lam`):** Package a section `Γ.A ⊢ b : B` as a `PiSection Γ A B`. -/
def lam {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (b : GraySection A.total B) : PiSection Γ A B :=
  ⟨b⟩

/-- **Curried section application (`app`):** Apply `f : PiSection Γ A B` to `t : GraySection Γ A`,
yielding a dependent section `DependentSection B t`. -/
def app {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (f : PiSection Γ A B) (t : GraySection Γ A) : DependentSection B t where
  toFunctor := StrictGrayFunctor.comp f.body.toFunctor t.toFunctor
  over_section := by
    rw [← StrictGrayFunctor.comp_assoc, f.body.section_law, StrictGrayFunctor.id_comp]

/-- **Curried section β-law:** `app (lam b) t` equals the composite `b ∘ t` (`rfl`). -/
theorem beta {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (b : GraySection A.total B) (t : GraySection Γ A) :
    (app (lam b) t).toFunctor = StrictGrayFunctor.comp b.toFunctor t.toFunctor :=
  rfl

/-- **Curried section η-law:** `lam f.body = f` (`rfl`). -/
theorem eta {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (f : PiSection Γ A B) : lam f.body = f :=
  rfl

end PiSection

/-- A **Σ-Natural 2-Cell Modification** between two parallel 1-cell transformations
`η, θ` on `F, G : StrictGrayFunctor A B`: commutes with every 2-cell `γ : p ⇒ p'`
of `A` up to the Gray interchanger `Σ^B` (resolving Obstruction D2!). -/
structure SigmaNatMod {A B : GrayCategory} (F G : StrictGrayFunctor A B)
    (η compG : (a : A.Obj) → B.Hom₁ (F.map₀ a) (G.map₀ a)) where
  comp : (a : A.Obj) → B.Hom₂ (η a) (compG a)
  nat₁ : ∀ {a b : A.Obj} (p : A.Hom₁ a b)
    (hη : B.comp₁ (η b) (F.map₁ p) = B.comp₁ (G.map₁ p) (η a))
    (hθ : B.comp₁ (compG b) (F.map₁ p) = B.comp₁ (G.map₁ p) (compG a)),
    (B.hom _ _).comp₁ (B.eqToHom₂ hθ) (B.whiskerR₂ (comp b) (F.map₁ p)) =
      (B.hom _ _).comp₁ (B.whiskerL₂ (G.map₁ p) (comp a)) (B.eqToHom₂ hη)
  /-- **Σ-Naturality Law:** On every 2-cell `γ : p ⇒ p'` in `A`, the modification
  `comp` commutes with `F.map₂ γ` and `G.map₂ γ` via `B.inter (comp b) (F.map₂ γ)`
  and `B.inter (G.map₂ γ) (comp a)`! -/
  sigma_nat₂ : ∀ {a b : A.Obj} {p p' : A.Hom₁ a b} (γ : A.Hom₂ p p')
    (hηp : B.comp₁ (η b) (F.map₁ p) = B.comp₁ (G.map₁ p) (η a))
    (hθp' : B.comp₁ (compG b) (F.map₁ p') = B.comp₁ (G.map₁ p') (compG a))
    (hsrc : (B.hom _ _).comp₁ (B.eqToHom₂ hθp') (B.interSrc (comp b) (F.map₂ γ)) =
            (B.hom _ _).comp₁ (B.interTgt (G.map₂ γ) (comp a)) (B.eqToHom₂ hηp))
    (htgt : (B.hom _ _).comp₁ (B.eqToHom₂ hθp') (B.interTgt (comp b) (F.map₂ γ)) =
            (B.hom _ _).comp₁ (B.interSrc (G.map₂ γ) (comp a)) (B.eqToHom₂ hηp)),
    (B.hom _ _).vcomp ((B.hom _ _).eqToHom₂ htgt)
      ((B.hom _ _).whiskerL (B.eqToHom₂ hθp') (B.inter (comp b) (F.map₂ γ))) =
    (B.hom _ _).vcomp
      ((B.hom _ _).whiskerR (B.interInv (G.map₂ γ) (comp a)) (B.eqToHom₂ hηp))
      ((B.hom _ _).eqToHom₂ hsrc)

/-! ## 5. Preservation of Koszul Non-Degeneracy under Dependent Π-Types -/

/-- **Theorem (Non-Degeneracy of Meta-Indexed Π Gray-Categories):**
For any inhabited index type `I` (`i₀ : I`), the pointwise product Gray-category
`P := GrayPi I (fun _ => dhttGrayCategory dirOddComputad.toComputad3)` has a strictly
non-trivial interchanger `P.inter β α` whose projection under `GrayPi.eval i₀`
followed by `superFunctor` evaluates to Koszul sign `-1` (`true`). -/
theorem pi_preserves_nondegeneracy (I : Type) (i₀ : I) :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let P := GrayPi I (fun _ => G)
    let f : P.Hom₁ (fun _ => .x0) (fun _ => .x1) := fun _ => Path1.single NonDegeneracy.DirGen1.f
    let f' : P.Hom₁ (fun _ => .x0) (fun _ => .x1) := fun _ => Path1.single NonDegeneracy.DirGen1.f'
    let g : P.Hom₁ (fun _ => .x1) (fun _ => .x2) := fun _ => Path1.single NonDegeneracy.DirGen1.g
    let g' : P.Hom₁ (fun _ => .x1) (fun _ => .x2) := fun _ => Path1.single NonDegeneracy.DirGen1.g'
    let α : P.Hom₂ f f' := fun _ => NonDegeneracy.dirAlpha
    let β : P.Hom₂ g g' := fun _ => NonDegeneracy.dirBeta
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      ((GrayPi.eval i₀).map₃ (P.inter β α))) = true :=
  NonDegeneracy.dirOdd_inter_sign

end TriDHTT
