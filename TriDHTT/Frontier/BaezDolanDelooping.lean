/-
  TriDHTT.Frontier.BaezDolanDelooping
  ===================================
  Baez–Dolan Periodic Table (n = 3):
  Constructive Delooping & Braided Monoidal Emergence from `TriDHTT.gpsCoherence`.

  Proves constructively (zero gaps, zero `Classical.choice`, zero custom
  postulates, Mathlib-free, strictly `Type 0`):
  (a) Every 1-object weak `GPSTricategory` (weak monoidal bicategory) strictifies
      via `TriDHTT.st` and `TriDHTT.gpsCoherence` to a 1-object `GrayCategory`
      (Gray-monoid).
  (b) Double delooping:
      - For any `GrayCategory` `G` and basepoint `pt : G.Obj`, the double loop
        category `Ω²(G, pt)` is a `StrictBraidedMonoidalCat` whose braiding is
        supplied by the Gray interchanger `G.inter` (satisfying both hexagon
        identities from Gray axioms G5 & G6).
      - Every `Biequivalence` induces a constructive bijection on 2-cells
        (`Biequivalence.hom2Equiv`).
      - Pulling back along `TriDHTT.gpsCoherence T`, every weak `GPSTricategory`
        `T` at any `pt : T.Obj` (and in particular every 1-object, 1-1-cell weak
        `GPSTricategory` on all of its 2-cells and 3-cells) yields a full weak
        `BraidedMonoidalCat` satisfying Mac Lane pentagon, triangle, and both
        weak hexagon identities.
  (c) Concrete non-symmetric witness `braidPhaseGray` (1-object, 1-1-cell) and
      `braidPhaseGPS := braidPhaseGray.toGPSTricategory`, proving genuine braiding
      (`Σ_{1,1} ≠ Σ⁻¹_{1,1}`, `¬ IsSymmetric`) rather than symmetry.
-/
import TriDHTT.Coherence.GPSCoherenceCohEnd2

set_option autoImplicit false

namespace TriDHTT.Frontier

/-! ## Section 1: Strict & Weak Braided Monoidal Categories -/

/-- A **strict braided monoidal category** (objects, morphisms, strictly associative
and strictly unital tensor product, and a natural invertible braiding `braid`
satisfying both hexagon identities and unit coherences). -/
structure StrictBraidedMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

  tensorObj : Obj → Obj → Obj
  tensorUnit : Obj
  tensorHom : ∀ {x₁ x₂ y₁ y₂ : Obj}, Hom x₁ x₂ → Hom y₁ y₂ →
    Hom (tensorObj x₁ y₁) (tensorObj x₂ y₂)
  tensor_id : ∀ (x y : Obj), tensorHom (id x) (id y) = id (tensorObj x y)
  tensor_comp : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : Obj}
    (f₂ : Hom x₂ x₃) (f₁ : Hom x₁ x₂) (g₂ : Hom y₂ y₃) (g₁ : Hom y₁ y₂),
    comp (tensorHom f₂ g₂) (tensorHom f₁ g₁) = tensorHom (comp f₂ f₁) (comp g₂ g₁)

  unit_tensor : ∀ (x : Obj), tensorObj tensorUnit x = x
  tensor_unit : ∀ (x : Obj), tensorObj x tensorUnit = x
  tensor_assoc : ∀ (x y z : Obj),
    tensorObj (tensorObj x y) z = tensorObj x (tensorObj y z)

  braid : ∀ (x y : Obj), Hom (tensorObj x y) (tensorObj y x)
  braidInv : ∀ (x y : Obj), Hom (tensorObj y x) (tensorObj x y)
  braid_inv_comp : ∀ (x y : Obj), comp (braidInv x y) (braid x y) = id (tensorObj x y)
  braid_comp_inv : ∀ (x y : Obj), comp (braid x y) (braidInv x y) = id (tensorObj y x)
  braid_natural : ∀ {x₁ x₂ y₁ y₂ : Obj} (f : Hom x₁ x₂) (g : Hom y₁ y₂),
    comp (tensorHom g f) (braid x₁ y₁) = comp (braid x₂ y₂) (tensorHom f g)

  /-- Transport morphism along propositional object equality. -/
  eqToHom : ∀ {x y : Obj}, x = y → Hom x y := fun {x y} h =>
    match y, h with
    | _, rfl => id x
  eqToHom_refl : ∀ (x : Obj), eqToHom (rfl : x = x) = id x

  /-- First hexagon identity: `c_{x ⊗ y, z} = (c_{x, z} ⊗ id_y) ∘ (id_x ⊗ c_{y, z})`
  (modulo strict associativity `eqToHom`). -/
  hexagon₁ : ∀ (x y z : Obj),
    braid (tensorObj x y) z =
      comp (eqToHom (tensor_assoc z x y))
        (comp (tensorHom (braid x z) (id y))
          (comp (eqToHom (tensor_assoc x z y).symm)
            (comp (tensorHom (id x) (braid y z))
              (eqToHom (tensor_assoc x y z)))))

  /-- Second hexagon identity: `c_{x, y ⊗ z} = (id_y ⊗ c_{x, z}) ∘ (c_{x, y} ⊗ id_z)`
  (modulo strict associativity `eqToHom`). -/
  hexagon₂ : ∀ (x y z : Obj),
    braid x (tensorObj y z) =
      comp (eqToHom (tensor_assoc y z x).symm)
        (comp (tensorHom (id y) (braid x z))
          (comp (eqToHom (tensor_assoc y x z))
            (comp (tensorHom (braid x y) (id z))
              (eqToHom (tensor_assoc x y z).symm))))

  /-- Left unit braiding degeneracy: `c_{I, x} = id_x` (modulo strict unitors). -/
  braid_unit_left : ∀ (x : Obj),
    comp (eqToHom (tensor_unit x)) (braid tensorUnit x) = eqToHom (unit_tensor x)

  /-- Right unit braiding degeneracy: `c_{x, I} = id_x` (modulo strict unitors). -/
  braid_unit_right : ∀ (x : Obj),
    comp (eqToHom (unit_tensor x)) (braid x tensorUnit) = eqToHom (tensor_unit x)

/-- A general (weak) **braided monoidal category** (Mac Lane pentagon, triangle,
natural invertible braiding, and both weak hexagon identities). -/
structure BraidedMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

  tensorObj : Obj → Obj → Obj
  tensorUnit : Obj
  tensorHom : ∀ {x₁ x₂ y₁ y₂ : Obj}, Hom x₁ x₂ → Hom y₁ y₂ →
    Hom (tensorObj x₁ y₁) (tensorObj x₂ y₂)
  tensor_id : ∀ (x y : Obj), tensorHom (id x) (id y) = id (tensorObj x y)
  tensor_comp : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : Obj}
    (f₂ : Hom x₂ x₃) (f₁ : Hom x₁ x₂) (g₂ : Hom y₂ y₃) (g₁ : Hom y₁ y₂),
    comp (tensorHom f₂ g₂) (tensorHom f₁ g₁) = tensorHom (comp f₂ f₁) (comp g₂ g₁)

  assocHom : ∀ (x y z : Obj), Hom (tensorObj (tensorObj x y) z) (tensorObj x (tensorObj y z))
  assocInv : ∀ (x y z : Obj), Hom (tensorObj x (tensorObj y z)) (tensorObj (tensorObj x y) z)
  assoc_inv_hom : ∀ (x y z : Obj), comp (assocInv x y z) (assocHom x y z) = id _
  assoc_hom_inv : ∀ (x y z : Obj), comp (assocHom x y z) (assocInv x y z) = id _
  assoc_natural : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : Obj}
    (f : Hom x₁ x₂) (g : Hom y₁ y₂) (h : Hom z₁ z₂),
    comp (tensorHom f (tensorHom g h)) (assocHom x₁ y₁ z₁) =
      comp (assocHom x₂ y₂ z₂) (tensorHom (tensorHom f g) h)

  leftUnitorHom : ∀ (x : Obj), Hom (tensorObj tensorUnit x) x
  leftUnitorInv : ∀ (x : Obj), Hom x (tensorObj tensorUnit x)
  leftUnitor_inv_hom : ∀ (x : Obj), comp (leftUnitorInv x) (leftUnitorHom x) = id _
  leftUnitor_hom_inv : ∀ (x : Obj), comp (leftUnitorHom x) (leftUnitorInv x) = id _
  leftUnitor_natural : ∀ {x y : Obj} (f : Hom x y),
    comp f (leftUnitorHom x) = comp (leftUnitorHom y) (tensorHom (id tensorUnit) f)

  rightUnitorHom : ∀ (x : Obj), Hom (tensorObj x tensorUnit) x
  rightUnitorInv : ∀ (x : Obj), Hom x (tensorObj x tensorUnit)
  rightUnitor_inv_hom : ∀ (x : Obj), comp (rightUnitorInv x) (rightUnitorHom x) = id _
  rightUnitor_hom_inv : ∀ (x : Obj), comp (rightUnitorHom x) (rightUnitorInv x) = id _
  rightUnitor_natural : ∀ {x y : Obj} (f : Hom x y),
    comp f (rightUnitorHom x) = comp (rightUnitorHom y) (tensorHom f (id tensorUnit))

  pentagon : ∀ (w x y z : Obj),
    comp (tensorHom (id w) (assocHom x y z))
      (comp (assocHom w (tensorObj x y) z) (tensorHom (assocHom w x y) (id z))) =
    comp (assocHom w x (tensorObj y z)) (assocHom (tensorObj w x) y z)

  triangle : ∀ (x y : Obj),
    comp (tensorHom (id x) (leftUnitorHom y)) (assocHom x tensorUnit y) =
      tensorHom (rightUnitorHom x) (id y)

  braid : ∀ (x y : Obj), Hom (tensorObj x y) (tensorObj y x)
  braidInv : ∀ (x y : Obj), Hom (tensorObj y x) (tensorObj x y)
  braid_inv_hom : ∀ (x y : Obj), comp (braidInv x y) (braid x y) = id (tensorObj x y)
  braid_hom_inv : ∀ (x y : Obj), comp (braid x y) (braidInv x y) = id (tensorObj y x)
  braid_natural : ∀ {x₁ x₂ y₁ y₂ : Obj} (f : Hom x₁ x₂) (g : Hom y₁ y₂),
    comp (tensorHom g f) (braid x₁ y₁) = comp (braid x₂ y₂) (tensorHom f g)

  /-- First weak hexagon identity:
  `c_{x⊗y, z} = α_{z,x,y} ∘ (c_{x,z} ⊗ id_y) ∘ α⁻¹_{x,z,y} ∘ (id_x ⊗ c_{y,z}) ∘ α_{x,y,z}`. -/
  hexagon₁ : ∀ (x y z : Obj),
    braid (tensorObj x y) z =
      comp (assocHom z x y)
        (comp (tensorHom (braid x z) (id y))
          (comp (assocInv x z y)
            (comp (tensorHom (id x) (braid y z))
              (assocHom x y z))))

  /-- Second weak hexagon identity:
  `c_{x, y⊗z} = α⁻¹_{y,z,x} ∘ (id_y ⊗ c_{x,z}) ∘ α_{y,x,z} ∘ (c_{x,y} ⊗ id_z) ∘ α⁻¹_{x,y,z}`. -/
  hexagon₂ : ∀ (x y z : Obj),
    braid x (tensorObj y z) =
      comp (assocInv y z x)
        (comp (tensorHom (id y) (braid x z))
          (comp (assocHom y x z)
            (comp (tensorHom (braid x y) (id z))
              (assocInv x y z))))

namespace BraidedMonoidalCat

/-- A braided monoidal category is **symmetric** if `c_{y,x} ∘ c_{x,y} = id_{x ⊗ y}`
for all objects `x, y`. -/
def IsSymmetric (M : BraidedMonoidalCat) : Prop :=
  ∀ (x y : M.Obj), M.comp (M.braid y x) (M.braid x y) = M.id (M.tensorObj x y)

/-- Symmetry is equivalent to `braid x y = braidInv y x` for all `x, y`. -/
theorem isSymmetric_iff_braid_eq_inv (M : BraidedMonoidalCat) :
    M.IsSymmetric ↔ ∀ (x y : M.Obj), M.braid x y = M.braidInv y x := by
  constructor
  · intro h x y
    have h1 := congrArg (M.comp (M.braidInv y x)) (h x y)
    rw [← M.comp_assoc, M.braid_inv_hom, M.id_comp, M.comp_id] at h1
    exact h1
  · intro h x y
    rw [h x y, M.braid_hom_inv]

end BraidedMonoidalCat

/-! ## Section 2: Part (a) — 1-Object Weak GPS Tricategories Strictify to Gray-Monoids -/

/-- Witness that a weak `GPSTricategory` has a unique object (weak monoidal bicategory). -/
structure IsOneObjGPS (T : GPSTricategory) where
  pt : T.Obj
  uniq : ∀ x : T.Obj, x = pt

/-- Witness that a `GrayCategory` has a unique object (Gray-monoid). -/
structure IsOneObjGray (G : GrayCategory) where
  pt : G.Obj
  uniq : ∀ x : G.Obj, x = pt

/-- Witness that a 1-object weak `GPSTricategory` also has a unique 1-cell. -/
structure IsOne1CellGPS (T : GPSTricategory) (h0 : IsOneObjGPS T) where
  uniq1 : ∀ f : T.Hom₁ h0.pt h0.pt, f = T.id₁ h0.pt

/-- Witness that a 1-object `GrayCategory` also has a unique 1-cell. -/
structure IsOne1CellGray (G : GrayCategory) (h0 : IsOneObjGray G) where
  uniq1 : ∀ f : G.Hom₁ h0.pt h0.pt, f = G.id₁ h0.pt

/-- **Baez–Dolan Periodic Table (n = 3, k = 1) — Constructive Gray-Monoid Strictification:**
Every 1-object weak `GPSTricategory` `T` (weak monoidal bicategory) strictifies via
`TriDHTT.st T` to a 1-object `GrayCategory` (Gray-monoid), with constructive
`Triequivalence T (st T).toGPSTricategory` given directly by `TriDHTT.gpsCoherence T`. -/
def oneObj_strictifies_to_grayMonoid (T : GPSTricategory) (h0 : IsOneObjGPS T) :
    Σ' (_ : IsOneObjGray (st T)), Triequivalence T (st T).toGPSTricategory :=
  ⟨⟨h0.pt, h0.uniq⟩, gpsCoherence T⟩

/-! ## Section 3: Part (b.1) — Double Delooping of Any `GrayCategory` (`grayLoop2Braided`) -/

section GrayLoop2

private theorem s2_whiskerL_id (K : Strict2Cat) {f g h : K.Obj} (β : K.Hom g h) (α : K.Hom f g) :
    K.whiskerL β (K.id₂ α) = K.id₂ (K.comp₁ β α) :=
  K.toStrict2CatCore.whiskerL_id β α

private theorem s2_whiskerR_id (K : Strict2Cat) {f g h : K.Obj} (β : K.Hom g h) (α : K.Hom f g) :
    K.whiskerR (K.id₂ β) α = K.id₂ (K.comp₁ β α) :=
  K.toStrict2CatCore.whiskerR_id β α

private theorem s2_whiskerL_vcomp (K : Strict2Cat) {f g h : K.Obj} (β : K.Hom g h)
    {α₁ α₂ α₃ : K.Hom f g} (Φ₂ : K.Hom2 α₂ α₃) (Φ₁ : K.Hom2 α₁ α₂) :
    K.whiskerL β (K.vcomp Φ₂ Φ₁) = K.vcomp (K.whiskerL β Φ₂) (K.whiskerL β Φ₁) :=
  K.toStrict2CatCore.whiskerL_vcomp β Φ₂ Φ₁

private theorem s2_whiskerR_vcomp (K : Strict2Cat) {f g h : K.Obj}
    {β₁ β₂ β₃ : K.Hom g h} (Ψ₂ : K.Hom2 β₂ β₃) (Ψ₁ : K.Hom2 β₁ β₂) (α : K.Hom f g) :
    K.whiskerR (K.vcomp Ψ₂ Ψ₁) α = K.vcomp (K.whiskerR Ψ₂ α) (K.whiskerR Ψ₁ α) :=
  K.toStrict2CatCore.whiskerR_vcomp Ψ₂ Ψ₁ α

private theorem s2_conjEq_vcomp (K : Strict2Cat) {f g : K.Obj}
    {α₁ α₂ β₁ β₂ γ₁ γ₂ : K.Hom f g}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
    (Ψ : K.Hom2 β₁ γ₁) (Φ : K.Hom2 α₁ β₁) :
    K.vcomp (K.conjEq hβ hγ Ψ) (K.conjEq hα hβ Φ) = K.conjEq hα hγ (K.vcomp Ψ Φ) :=
  K.toStrict2CatCore.conjEq_vcomp hα hβ hγ Ψ Φ

private theorem s2_conjEq_id (K : Strict2Cat) {f g : K.Obj} {α₁ α₂ : K.Hom f g}
    (hα : α₁ = α₂) : K.conjEq hα hα (K.id₂ α₁) = K.id₂ α₂ :=
  K.toStrict2CatCore.conjEq_id hα

private theorem s2_hcomp_idL_vcomp (K : Strict2Cat) {a b c : K.Obj} (u : K.Hom b c)
    {f g h : K.Hom a b} (Ψ : K.Hom2 g h) (Φ : K.Hom2 f g) :
    K.hcomp (K.id₂ u) (K.vcomp Ψ Φ) = K.vcomp (K.hcomp (K.id₂ u) Ψ) (K.hcomp (K.id₂ u) Φ) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_hcomp_idR_vcomp (K : Strict2Cat) {a b c : K.Obj}
    {f g h : K.Hom b c} (Ψ : K.Hom2 g h) (Φ : K.Hom2 f g) (u : K.Hom a b) :
    K.hcomp (K.vcomp Ψ Φ) (K.id₂ u) = K.vcomp (K.hcomp Ψ (K.id₂ u)) (K.hcomp Φ (K.id₂ u)) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_eqToHom₂_refl (K : Strict2Cat) {f g : K.Obj} (α : K.Hom f g) :
    K.eqToHom₂ (rfl : α = α) = K.id₂ α := rfl

private theorem s2_eqToHom₂_trans (K : Strict2Cat) {f g : K.Obj} {α β γ : K.Hom f g}
    (h₁ : α = β) (h₂ : β = γ) :
    K.vcomp (K.eqToHom₂ h₂) (K.eqToHom₂ h₁) = K.eqToHom₂ (h₁.trans h₂) :=
  K.toStrict2CatCore.eqToHom₂_trans h₁ h₂

private theorem s2_conjEq_split (K : Strict2Cat) {f g : K.Obj}
    {α₁ αm α₂ β₁ βm β₂ : K.Hom f g}
    (hα1 : α₁ = αm) (hα2 : αm = α₂) (hβ1 : β₁ = βm) (hβ2 : βm = β₂)
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (Φ : K.Hom2 α₁ β₁) :
    K.conjEq hα hβ Φ = K.conjEq hα2 hβ2 (K.conjEq hα1 hβ1 Φ) := by
  cases hα1; cases hα2; cases hβ1; cases hβ2
  simp only [Strict2Cat.conjEq, Strict2CatCore.conjEq_refl]

private theorem s2_conjEq_of_comm (K : Strict2Cat) {f g : K.Obj}
    {α₁ α₂ β₁ β₂ : K.Hom f g} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (Φ : K.Hom2 α₁ β₁) (Ψ : K.Hom2 α₂ β₂)
    (h : K.vcomp (K.eqToHom₂ hβ) Φ = K.vcomp Ψ (K.eqToHom₂ hα)) :
    K.conjEq hα hβ Φ = Ψ := by
  cases hα; cases hβ
  simp only [Strict2Cat.conjEq, Strict2CatCore.conjEq_refl]
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂_refl] at h
  rw [K.id_vcomp, K.vcomp_id] at h
  exact h

private theorem s2_conjEq_eqToHom₂ (K : Strict2Cat) {f g : K.Obj}
    {u v a b : K.Hom f g} (huv : u = v) (hu : u = a) (hv : v = b) (hab : a = b) :
    K.conjEq hu hv (K.eqToHom₂ huv) = K.eqToHom₂ hab := by
  cases huv; cases hu; cases hv
  exact s2_conjEq_id K rfl

variable (G : GrayCategory) (pt : G.Obj)

private abbrev loop2Cat : Strict2Cat := G.hom pt pt

private abbrev loop2Id : (loop2Cat G pt).Obj := G.id₁ pt

private abbrev loop2E : (loop2Cat G pt).Hom (G.comp₁ (loop2Id G pt) (loop2Id G pt)) (loop2Id G pt) :=
  (loop2Cat G pt).eqToHom₁ (G.id_comp₁ (loop2Id G pt))

private abbrev loop2EInv : (loop2Cat G pt).Hom (loop2Id G pt) (G.comp₁ (loop2Id G pt) (loop2Id G pt)) :=
  (loop2Cat G pt).eqToHom₁ (G.id_comp₁ (loop2Id G pt)).symm

private theorem loop2_e_eInv :
    (loop2Cat G pt).comp₁ (loop2E G pt) (loop2EInv G pt) = (loop2Cat G pt).id₁ (loop2Id G pt) :=
  (loop2Cat G pt).toStrict2CatCore.eqToHom₁_trans (G.id_comp₁ (loop2Id G pt)).symm (G.id_comp₁ (loop2Id G pt))

private theorem loop2_eInv_e :
    (loop2Cat G pt).comp₁ (loop2EInv G pt) (loop2E G pt) =
      (loop2Cat G pt).id₁ (G.comp₁ (loop2Id G pt) (loop2Id G pt)) :=
  (loop2Cat G pt).toStrict2CatCore.eqToHom₁_trans (G.id_comp₁ (loop2Id G pt)) (G.id_comp₁ (loop2Id G pt)).symm

private theorem loop2_whiskerL_conj (α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).comp₁
      ((loop2Cat G pt).comp₁ (loop2E G pt) (G.whiskerL₂ (loop2Id G pt) α))
      (loop2EInv G pt) = α := by
  rw [G.id_whiskerL₂ α, (loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]

private theorem loop2_whiskerR_conj (β : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).comp₁
      ((loop2Cat G pt).comp₁ (loop2E G pt) (G.whiskerR₂ β (loop2Id G pt)))
      (loop2EInv G pt) = β := by
  have h := G.whiskerR_id₂ β
  rw [h, (loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]

private theorem loop2_interSrc_eq (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).comp₁
      ((loop2Cat G pt).comp₁ (loop2E G pt) (G.interSrc β α))
      (loop2EInv G pt) =
    (loop2Cat G pt).comp₁ β α := by
  unfold GrayCore.interSrc
  let K := loop2Cat G pt
  let e := loop2E G pt
  let eI := loop2EInv G pt
  calc K.comp₁ (K.comp₁ e (K.comp₁ (G.whiskerR₂ β (loop2Id G pt)) (G.whiskerL₂ (loop2Id G pt) α))) eI
      = K.comp₁ (K.comp₁ (K.comp₁ e (G.whiskerR₂ β (loop2Id G pt))) (G.whiskerL₂ (loop2Id G pt) α)) eI := by
          rw [← K.assoc₁]
    _ = K.comp₁ (K.comp₁ (K.comp₁ β e) (G.whiskerL₂ (loop2Id G pt) α)) eI := by
          rw [G.whiskerR_id₂ β]
    _ = K.comp₁ (K.comp₁ β (K.comp₁ e (G.whiskerL₂ (loop2Id G pt) α))) eI := by
          rw [K.assoc₁ β e (G.whiskerL₂ (loop2Id G pt) α)]
    _ = K.comp₁ (K.comp₁ β (K.comp₁ α e)) eI := by
          rw [G.id_whiskerL₂ α]
    _ = K.comp₁ (K.comp₁ (K.comp₁ β α) e) eI := by
          rw [← K.assoc₁]
    _ = K.comp₁ (K.comp₁ β α) (K.comp₁ e eI) := K.assoc₁ _ _ _
    _ = K.comp₁ β α := by rw [loop2_e_eInv, K.comp₁_id]

private theorem loop2_interTgt_eq (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).comp₁
      ((loop2Cat G pt).comp₁ (loop2E G pt) (G.interTgt β α))
      (loop2EInv G pt) =
    (loop2Cat G pt).comp₁ α β := by
  unfold GrayCore.interTgt
  let K := loop2Cat G pt
  let e := loop2E G pt
  let eI := loop2EInv G pt
  calc K.comp₁ (K.comp₁ e (K.comp₁ (G.whiskerL₂ (loop2Id G pt) α) (G.whiskerR₂ β (loop2Id G pt)))) eI
      = K.comp₁ (K.comp₁ (K.comp₁ e (G.whiskerL₂ (loop2Id G pt) α)) (G.whiskerR₂ β (loop2Id G pt))) eI := by
          rw [← K.assoc₁]
    _ = K.comp₁ (K.comp₁ (K.comp₁ α e) (G.whiskerR₂ β (loop2Id G pt))) eI := by
          rw [G.id_whiskerL₂ α]
    _ = K.comp₁ (K.comp₁ α (K.comp₁ e (G.whiskerR₂ β (loop2Id G pt)))) eI := by
          rw [K.assoc₁ α e (G.whiskerR₂ β (loop2Id G pt))]
    _ = K.comp₁ (K.comp₁ α (K.comp₁ β e)) eI := by
          rw [G.whiskerR_id₂ β]
    _ = K.comp₁ (K.comp₁ (K.comp₁ α β) e) eI := by
          rw [← K.assoc₁]
    _ = K.comp₁ (K.comp₁ α β) (K.comp₁ e eI) := K.assoc₁ _ _ _
    _ = K.comp₁ α β := by rw [loop2_e_eInv, K.comp₁_id]

/-- Conjugation of a 3-cell `Φ` on `comp₁ I I` by `e` and `e⁻¹`. -/
private def loop2Conj {u v : G.Hom₂ (G.comp₁ (loop2Id G pt) (loop2Id G pt))
    (G.comp₁ (loop2Id G pt) (loop2Id G pt))}
    (Φ : G.Hom₃ u v) :
    G.Hom₃
      ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) u) (loop2EInv G pt))
      ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) v) (loop2EInv G pt)) :=
  (loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerL (loop2E G pt) Φ) (loop2EInv G pt)

private theorem loop2Conj_id (u : G.Hom₂ (G.comp₁ (loop2Id G pt) (loop2Id G pt))
    (G.comp₁ (loop2Id G pt) (loop2Id G pt))) :
    loop2Conj G pt ((loop2Cat G pt).id₂ u) = (loop2Cat G pt).id₂ _ := by
  unfold loop2Conj
  rw [s2_whiskerL_id, s2_whiskerR_id]

private theorem loop2Conj_vcomp {u v w : G.Hom₂ (G.comp₁ (loop2Id G pt) (loop2Id G pt))
    (G.comp₁ (loop2Id G pt) (loop2Id G pt))}
    (Ψ : G.Hom₃ v w) (Φ : G.Hom₃ u v) :
    loop2Conj G pt ((loop2Cat G pt).vcomp Ψ Φ) =
      (loop2Cat G pt).vcomp (loop2Conj G pt Ψ) (loop2Conj G pt Φ) := by
  unfold loop2Conj
  rw [s2_whiskerL_vcomp, s2_whiskerR_vcomp]

private theorem loop2Conj_eqToHom₂ {u v : G.Hom₂ (G.comp₁ (loop2Id G pt) (loop2Id G pt))
    (G.comp₁ (loop2Id G pt) (loop2Id G pt))} (h : u = v) :
    loop2Conj G pt ((loop2Cat G pt).eqToHom₂ h) =
      (loop2Cat G pt).eqToHom₂ (by rw [h]) := by
  cases h
  exact loop2Conj_id G pt u

/-- Transporting `loop2Conj` across a horizontal composite `u₂ •₂ u₁` splits into
`hcomp` of the two conjugated pieces. -/
private theorem loop2Conj_hcomp
    {u₂ v₂ u₁ v₁ : G.Hom₂ (G.comp₁ (loop2Id G pt) (loop2Id G pt))
        (G.comp₁ (loop2Id G pt) (loop2Id G pt))}
    (Ψ : G.Hom₃ u₂ v₂) (Φ : G.Hom₃ u₁ v₁)
    {a₂ b₂ a₁ b₁ : G.Hom₂ (loop2Id G pt) (loop2Id G pt)}
    (hu₂ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) u₂) (loop2EInv G pt) = a₂)
    (hv₂ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) v₂) (loop2EInv G pt) = b₂)
    (hu₁ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) u₁) (loop2EInv G pt) = a₁)
    (hv₁ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) v₁) (loop2EInv G pt) = b₁)
    (hu : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) ((loop2Cat G pt).comp₁ u₂ u₁)) (loop2EInv G pt) =
          (loop2Cat G pt).comp₁ a₂ a₁)
    (hv : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) ((loop2Cat G pt).comp₁ v₂ v₁)) (loop2EInv G pt) =
          (loop2Cat G pt).comp₁ b₂ b₁) :
    (loop2Cat G pt).conjEq hu hv (loop2Conj G pt ((loop2Cat G pt).hcomp Ψ Φ)) =
      (loop2Cat G pt).hcomp
        ((loop2Cat G pt).conjEq hu₂ hv₂ (loop2Conj G pt Ψ))
        ((loop2Cat G pt).conjEq hu₁ hv₁ (loop2Conj G pt Φ)) := by
  have gen : ∀ (X : (loop2Cat G pt).Obj) (hX : X = loop2Id G pt)
      {u₂ v₂ u₁ v₁ : (loop2Cat G pt).Hom X X}
      (Ψ : (loop2Cat G pt).Hom2 u₂ v₂) (Φ : (loop2Cat G pt).Hom2 u₁ v₁)
      {a₂ b₂ a₁ b₁ : (loop2Cat G pt).Hom (loop2Id G pt) (loop2Id G pt)}
      (hu₂ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) u₂) ((loop2Cat G pt).eqToHom₁ hX.symm) = a₂)
      (hv₂ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) v₂) ((loop2Cat G pt).eqToHom₁ hX.symm) = b₂)
      (hu₁ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) u₁) ((loop2Cat G pt).eqToHom₁ hX.symm) = a₁)
      (hv₁ : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) v₁) ((loop2Cat G pt).eqToHom₁ hX.symm) = b₁)
      (hu : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) ((loop2Cat G pt).comp₁ u₂ u₁)) ((loop2Cat G pt).eqToHom₁ hX.symm) = (loop2Cat G pt).comp₁ a₂ a₁)
      (hv : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).eqToHom₁ hX) ((loop2Cat G pt).comp₁ v₂ v₁)) ((loop2Cat G pt).eqToHom₁ hX.symm) = (loop2Cat G pt).comp₁ b₂ b₁),
      (loop2Cat G pt).conjEq hu hv ((loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerL ((loop2Cat G pt).eqToHom₁ hX) ((loop2Cat G pt).hcomp Ψ Φ)) ((loop2Cat G pt).eqToHom₁ hX.symm)) =
        (loop2Cat G pt).hcomp
          ((loop2Cat G pt).conjEq hu₂ hv₂ ((loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerL ((loop2Cat G pt).eqToHom₁ hX) Ψ) ((loop2Cat G pt).eqToHom₁ hX.symm)))
          ((loop2Cat G pt).conjEq hu₁ hv₁ ((loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerL ((loop2Cat G pt).eqToHom₁ hX) Φ) ((loop2Cat G pt).eqToHom₁ hX.symm))) := by
    intro X hX
    cases hX
    let K := loop2Cat G pt
    let I := loop2Id G pt
    intro u₂ v₂ u₁ v₁ Ψ Φ a₂ b₂ a₁ b₁ hu₂ hv₂ hu₁ hv₁ hu hv
    have strip : ∀ {x y : K.Hom I I} (Θ : K.Hom2 x y) {a b : K.Hom I I}
        (hx : K.comp₁ (K.comp₁ (K.id₁ I) x) (K.id₁ I) = a)
        (hy : K.comp₁ (K.comp₁ (K.id₁ I) y) (K.id₁ I) = b),
        K.conjEq hx hy (K.whiskerR (K.whiskerL (K.id₁ I) Θ) (K.id₁ I)) =
          K.conjEq (by rw [K.id_comp₁, K.comp₁_id] at hx; exact hx)
                   (by rw [K.id_comp₁, K.comp₁_id] at hy; exact hy) Θ := by
      intro x y Θ a b hx hy
      have hx0 : x = a := by rw [K.id_comp₁, K.comp₁_id] at hx; exact hx
      have hy0 : y = b := by rw [K.id_comp₁, K.comp₁_id] at hy; exact hy
      subst hx0; subst hy0
      rw [s2_conjEq_split K (K.comp₁_id (K.comp₁ (K.id₁ I) x)) (K.id_comp₁ x)
            (K.comp₁_id (K.comp₁ (K.id₁ I) y)) (K.id_comp₁ y) hx hy]
      dsimp only [Strict2Cat.whiskerR, Strict2CatCore.whiskerR, Strict2Cat.whiskerL, Strict2CatCore.whiskerL]
      rw [s2_conjEq_of_comm K (K.comp₁_id _) (K.comp₁_id _) _ _ (K.hcomp_id_right (K.hcomp (K.id₂ (K.id₁ I)) Θ)),
          s2_conjEq_of_comm K (K.id_comp₁ _) (K.id_comp₁ _) _ _ (K.id_hcomp Θ)]
      simp only [Strict2Cat.conjEq, Strict2CatCore.conjEq_refl]
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at hu₂ hv₂ hu₁ hv₁ hu hv ⊢
    rw [strip (K.hcomp Ψ Φ) hu hv, strip Ψ hu₂ hv₂, strip Φ hu₁ hv₁]
    have h1 : u₂ = a₂ := by rw [K.id_comp₁, K.comp₁_id] at hu₂; exact hu₂
    have h2 : v₂ = b₂ := by rw [K.id_comp₁, K.comp₁_id] at hv₂; exact hv₂
    have h3 : u₁ = a₁ := by rw [K.id_comp₁, K.comp₁_id] at hu₁; exact hu₁
    have h4 : v₁ = b₁ := by rw [K.id_comp₁, K.comp₁_id] at hv₁; exact hv₁
    subst h1; subst h2; subst h3; subst h4
    simp only [Strict2Cat.conjEq, Strict2CatCore.conjEq_refl]
    rfl
  exact gen (G.comp₁ (loop2Id G pt) (loop2Id G pt)) (G.id_comp₁ (loop2Id G pt)) Ψ Φ hu₂ hv₂ hu₁ hv₁ hu hv

/-- Helper: right-whiskering by `e` then `e⁻¹` conjugated to `α₁ → α₂` equals `Φ`. -/
private theorem loop2_whiskerR_e_eInv
    {α₁ α₂ : G.Hom₂ (loop2Id G pt) (loop2Id G pt)} (Φ : G.Hom₃ α₁ α₂)
    (p1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₁ (loop2E G pt)) (loop2EInv G pt) = α₁)
    (p2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₂ (loop2E G pt)) (loop2EInv G pt) = α₂) :
    (loop2Cat G pt).conjEq p1 p2
      ((loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerR Φ (loop2E G pt)) (loop2EInv G pt)) = Φ := by
  have gen : ∀ (X : (loop2Cat G pt).Obj) (hX : X = loop2Id G pt)
      (q1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₁ ((loop2Cat G pt).eqToHom₁ hX)) ((loop2Cat G pt).eqToHom₁ hX.symm) = α₁)
      (q2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₂ ((loop2Cat G pt).eqToHom₁ hX)) ((loop2Cat G pt).eqToHom₁ hX.symm) = α₂),
      (loop2Cat G pt).conjEq q1 q2
        ((loop2Cat G pt).whiskerR ((loop2Cat G pt).whiskerR Φ ((loop2Cat G pt).eqToHom₁ hX)) ((loop2Cat G pt).eqToHom₁ hX.symm)) = Φ := by
    intro X hX
    cases hX
    let K := loop2Cat G pt
    let I := loop2Id G pt
    intro q1 q2
    dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at q1 q2 ⊢
    rw [s2_conjEq_split K (K.comp₁_id (K.comp₁ α₁ (K.id₁ I))) (K.comp₁_id α₁)
          (K.comp₁_id (K.comp₁ α₂ (K.id₁ I))) (K.comp₁_id α₂) q1 q2]
    dsimp only [Strict2Cat.whiskerR, Strict2CatCore.whiskerR]
    rw [s2_conjEq_of_comm K (K.comp₁_id _) (K.comp₁_id _) _ _ (K.hcomp_id_right (K.hcomp Φ (K.id₂ (K.id₁ I)))),
        s2_conjEq_of_comm K (K.comp₁_id _) (K.comp₁_id _) _ _ (K.hcomp_id_right Φ)]
  exact gen (G.comp₁ (loop2Id G pt) (loop2Id G pt)) (G.id_comp₁ (loop2Id G pt)) p1 p2

/-- Naturality of `loop2Conj` with `whiskerL₃`: conjugating `I ◁₃ Φ` equals `Φ`. -/
private theorem loop2Conj_whiskerL₃
    {α₁ α₂ : G.Hom₂ (loop2Id G pt) (loop2Id G pt)} (Φ : G.Hom₃ α₁ α₂) :
    (loop2Cat G pt).conjEq (loop2_whiskerL_conj G pt α₁) (loop2_whiskerL_conj G pt α₂)
      (loop2Conj G pt (G.whiskerL₃ (loop2Id G pt) Φ)) = Φ := by
  have h3 := G.id_whiskerL₃ Φ
  have h4 := congrArg (fun z => (loop2Cat G pt).whiskerR z (loop2EInv G pt)) h3
  rw [s2_whiskerR_vcomp, s2_whiskerR_vcomp] at h4
  have hE1 : (loop2Cat G pt).whiskerR ((loop2Cat G pt).eqToHom₂ (G.id_whiskerL₂ α₂)) (loop2EInv G pt) =
      (loop2Cat G pt).eqToHom₂ (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.id_whiskerL₂ α₂)) :=
    (loop2Cat G pt).toStrict2CatCore.hcomp_eqToHom₂ (G.id_whiskerL₂ α₂) rfl
  have hE2 : (loop2Cat G pt).whiskerR ((loop2Cat G pt).eqToHom₂ (G.id_whiskerL₂ α₁)) (loop2EInv G pt) =
      (loop2Cat G pt).eqToHom₂ (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.id_whiskerL₂ α₁)) :=
    (loop2Cat G pt).toStrict2CatCore.hcomp_eqToHom₂ (G.id_whiskerL₂ α₁) rfl
  rw [hE1, hE2] at h4
  have hp1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₁ (loop2E G pt)) (loop2EInv G pt) = α₁ := by
    rw [(loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]
  have hp2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α₂ (loop2E G pt)) (loop2EInv G pt) = α₂ := by
    rw [(loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]
  rw [s2_conjEq_split (loop2Cat G pt)
        (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.id_whiskerL₂ α₁)) hp1
        (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.id_whiskerL₂ α₂)) hp2
        (loop2_whiskerL_conj G pt α₁) (loop2_whiskerL_conj G pt α₂)]
  unfold loop2Conj
  rw [s2_conjEq_of_comm (loop2Cat G pt) _ _ _ _ h4]
  exact loop2_whiskerR_e_eInv G pt Φ hp1 hp2

/-- Naturality of `loop2Conj` with `whiskerR₃`: conjugating `Ψ ▷₃ I` equals `Ψ`. -/
private theorem loop2Conj_whiskerR₃
    {β₁ β₂ : G.Hom₂ (loop2Id G pt) (loop2Id G pt)} (Ψ : G.Hom₃ β₁ β₂) :
    (loop2Cat G pt).conjEq (loop2_whiskerR_conj G pt β₁) (loop2_whiskerR_conj G pt β₂)
      (loop2Conj G pt (G.whiskerR₃ Ψ (loop2Id G pt))) = Ψ := by
  have h3 := G.whiskerR_id₃ Ψ
  have h4 := congrArg (fun z => (loop2Cat G pt).whiskerR z (loop2EInv G pt)) h3
  rw [s2_whiskerR_vcomp, s2_whiskerR_vcomp] at h4
  have hE1 : (loop2Cat G pt).whiskerR ((loop2Cat G pt).eqToHom₂ (G.whiskerR_id₂ β₂)) (loop2EInv G pt) =
      (loop2Cat G pt).eqToHom₂ (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.whiskerR_id₂ β₂)) :=
    (loop2Cat G pt).toStrict2CatCore.hcomp_eqToHom₂ (G.whiskerR_id₂ β₂) rfl
  have hE2 : (loop2Cat G pt).whiskerR ((loop2Cat G pt).eqToHom₂ (G.whiskerR_id₂ β₁)) (loop2EInv G pt) =
      (loop2Cat G pt).eqToHom₂ (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.whiskerR_id₂ β₁)) :=
    (loop2Cat G pt).toStrict2CatCore.hcomp_eqToHom₂ (G.whiskerR_id₂ β₁) rfl
  rw [hE1, hE2] at h4
  have hp1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β₁ (loop2E G pt)) (loop2EInv G pt) = β₁ := by
    rw [(loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]
  have hp2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β₂ (loop2E G pt)) (loop2EInv G pt) = β₂ := by
    rw [(loop2Cat G pt).assoc₁, loop2_e_eInv, (loop2Cat G pt).comp₁_id]
  rw [s2_conjEq_split (loop2Cat G pt)
        (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.whiskerR_id₂ β₁)) hp1
        (congrArg (fun w => (loop2Cat G pt).comp₁ w (loop2EInv G pt)) (G.whiskerR_id₂ β₂)) hp2
        (loop2_whiskerR_conj G pt β₁) (loop2_whiskerR_conj G pt β₂)]
  unfold loop2Conj
  rw [s2_conjEq_of_comm (loop2Cat G pt) _ _ _ _ h4]
  exact loop2_whiskerR_e_eInv G pt Ψ hp1 hp2

/-- The braiding `c_{β, α} : β •₂ α ⇛ α •₂ β` on `Ω²(G, pt)` induced by the Gray
interchanger `G.inter β α`. -/
def grayLoop2Braid (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    G.Hom₃ ((loop2Cat G pt).comp₁ β α) ((loop2Cat G pt).comp₁ α β) :=
  (loop2Cat G pt).conjEq (loop2_interSrc_eq G pt β α) (loop2_interTgt_eq G pt β α)
    (loop2Conj G pt (G.inter β α))

/-- Inverse braiding `c⁻¹_{β, α} : α •₂ β ⇛ β •₂ α` on `Ω²(G, pt)` induced by `G.interInv β α`. -/
def grayLoop2BraidInv (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    G.Hom₃ ((loop2Cat G pt).comp₁ α β) ((loop2Cat G pt).comp₁ β α) :=
  (loop2Cat G pt).conjEq (loop2_interTgt_eq G pt β α) (loop2_interSrc_eq G pt β α)
    (loop2Conj G pt (G.interInv β α))

private theorem grayLoop2Braid_inv_comp (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).vcomp (grayLoop2BraidInv G pt β α) (grayLoop2Braid G pt β α) =
      (loop2Cat G pt).id₂ ((loop2Cat G pt).comp₁ β α) := by
  unfold grayLoop2BraidInv grayLoop2Braid
  rw [s2_conjEq_vcomp, ← loop2Conj_vcomp, G.inter_inv_comp, loop2Conj_id, s2_conjEq_id]

private theorem grayLoop2Braid_comp_inv (β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).vcomp (grayLoop2Braid G pt β α) (grayLoop2BraidInv G pt β α) =
      (loop2Cat G pt).id₂ ((loop2Cat G pt).comp₁ α β) := by
  unfold grayLoop2BraidInv grayLoop2Braid
  rw [s2_conjEq_vcomp, ← loop2Conj_vcomp, G.inter_comp_inv, loop2Conj_id, s2_conjEq_id]

private theorem grayLoop2Braid_natural
    {β₁ β₂ α₁ α₂ : G.Hom₂ (loop2Id G pt) (loop2Id G pt)}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    (loop2Cat G pt).vcomp ((loop2Cat G pt).hcomp Φ Ψ) (grayLoop2Braid G pt β₁ α₁) =
      (loop2Cat G pt).vcomp (grayLoop2Braid G pt β₂ α₂) ((loop2Cat G pt).hcomp Ψ Φ) := by
  have hNat := congrArg (loop2Conj G pt) (G.inter_natural Ψ Φ)
  rw [loop2Conj_vcomp, loop2Conj_vcomp] at hNat
  have hC := congrArg ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt β₁ α₁) (loop2_interTgt_eq G pt β₂ α₂)) hNat
  rw [← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt β₁ α₁) (loop2_interTgt_eq G pt β₁ α₁)
        (loop2_interTgt_eq G pt β₂ α₂),
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt β₁ α₁) (loop2_interSrc_eq G pt β₂ α₂)
        (loop2_interTgt_eq G pt β₂ α₂)] at hC
  rw [loop2Conj_hcomp G pt (G.whiskerL₃ (loop2Id G pt) Φ) (G.whiskerR₃ Ψ (loop2Id G pt))
        (loop2_whiskerL_conj G pt α₁) (loop2_whiskerL_conj G pt α₂)
        (loop2_whiskerR_conj G pt β₁) (loop2_whiskerR_conj G pt β₂)
        (loop2_interTgt_eq G pt β₁ α₁) (loop2_interTgt_eq G pt β₂ α₂),
      loop2Conj_hcomp G pt (G.whiskerR₃ Ψ (loop2Id G pt)) (G.whiskerL₃ (loop2Id G pt) Φ)
        (loop2_whiskerR_conj G pt β₁) (loop2_whiskerR_conj G pt β₂)
        (loop2_whiskerL_conj G pt α₁) (loop2_whiskerL_conj G pt α₂)
        (loop2_interSrc_eq G pt β₁ α₁) (loop2_interSrc_eq G pt β₂ α₂),
      loop2Conj_whiskerL₃, loop2Conj_whiskerR₃] at hC
  exact hC

private theorem grayLoop2Braid_hexagon₁ (γ β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    grayLoop2Braid G pt ((loop2Cat G pt).comp₁ γ β) α =
      (loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ α γ β))
        ((loop2Cat G pt).vcomp ((loop2Cat G pt).hcomp (grayLoop2Braid G pt γ α) ((loop2Cat G pt).id₂ β))
          ((loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ γ α β).symm)
            ((loop2Cat G pt).vcomp ((loop2Cat G pt).hcomp ((loop2Cat G pt).id₂ γ) (grayLoop2Braid G pt β α))
              ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ γ β α))))) := by
  have hG5 := congrArg (loop2Conj G pt) (G.inter_comp_left γ β α)
  simp only [loop2Conj_vcomp, loop2Conj_eqToHom₂] at hG5
  unfold grayLoop2Braid
  rw [hG5]
  have hS : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.whiskerR₂ γ (loop2Id G pt)) (G.interSrc β α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ γ ((loop2Cat G pt).comp₁ β α) := by
    rw [← G.toGrayCore.interSrc_comp_left γ β α, loop2_interSrc_eq, (loop2Cat G pt).assoc₁]
  have hM1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.whiskerR₂ γ (loop2Id G pt)) (G.interTgt β α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ γ ((loop2Cat G pt).comp₁ α β) := by
    calc (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
            ((loop2Cat G pt).comp₁ (G.whiskerR₂ γ (loop2Id G pt)) (G.interTgt β α))) (loop2EInv G pt)
        = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
            (G.whiskerR₂ γ (loop2Id G pt))) (G.interTgt β α)) (loop2EInv G pt) := by
            rw [← (loop2Cat G pt).assoc₁]
      _ = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ γ (loop2E G pt))
            (G.interTgt β α)) (loop2EInv G pt) := by
            rw [G.whiskerR_id₂ γ]
      _ = (loop2Cat G pt).comp₁ γ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
            (G.interTgt β α)) (loop2EInv G pt)) := by
            rw [(loop2Cat G pt).assoc₁ γ (loop2E G pt) (G.interTgt β α), (loop2Cat G pt).assoc₁]
      _ = (loop2Cat G pt).comp₁ γ ((loop2Cat G pt).comp₁ α β) := by rw [loop2_interTgt_eq]
  have hM2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.interSrc γ α) (G.whiskerR₂ β (loop2Id G pt)))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ γ α) β := by
    rw [← G.toGrayCore.interMid_comp_left γ β α, hM1, (loop2Cat G pt).assoc₁]
  have hT : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.interTgt γ α) (G.whiskerR₂ β (loop2Id G pt)))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ α γ) β := by
    rw [G.toGrayCore.interTgt_comp_left γ β α, loop2_interTgt_eq, (loop2Cat G pt).assoc₁]
  rw [← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt ((loop2Cat G pt).comp₁ γ β) α) hT
        (loop2_interTgt_eq G pt ((loop2Cat G pt).comp₁ γ β) α),
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt ((loop2Cat G pt).comp₁ γ β) α) hM2 hT,
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt ((loop2Cat G pt).comp₁ γ β) α) hM1 hM2,
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt ((loop2Cat G pt).comp₁ γ β) α) hS hM1]
  rw [s2_conjEq_eqToHom₂ (loop2Cat G pt) _ hT (loop2_interTgt_eq G pt ((loop2Cat G pt).comp₁ γ β) α)
        ((loop2Cat G pt).assoc₁ α γ β),
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ hM1 hM2 ((loop2Cat G pt).assoc₁ γ α β).symm,
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interSrc_eq G pt ((loop2Cat G pt).comp₁ γ β) α) hS
        ((loop2Cat G pt).assoc₁ γ β α)]
  have hL : (loop2Cat G pt).conjEq hS hM1
      (loop2Conj G pt ((loop2Cat G pt).whiskerL (G.whiskerR₂ γ (loop2Id G pt)) (G.inter β α))) =
      (loop2Cat G pt).hcomp ((loop2Cat G pt).id₂ γ)
        ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt β α) (loop2_interTgt_eq G pt β α)
          (loop2Conj G pt (G.inter β α))) := by
    dsimp only [Strict2Cat.whiskerL, Strict2CatCore.whiskerL]
    rw [loop2Conj_hcomp G pt ((loop2Cat G pt).id₂ (G.whiskerR₂ γ (loop2Id G pt))) (G.inter β α)
          (loop2_whiskerR_conj G pt γ) (loop2_whiskerR_conj G pt γ)
          (loop2_interSrc_eq G pt β α) (loop2_interTgt_eq G pt β α) hS hM1,
        loop2Conj_id, s2_conjEq_id]
  have hR : (loop2Cat G pt).conjEq hM2 hT
      (loop2Conj G pt ((loop2Cat G pt).whiskerR (G.inter γ α) (G.whiskerR₂ β (loop2Id G pt)))) =
      (loop2Cat G pt).hcomp
        ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt γ α) (loop2_interTgt_eq G pt γ α)
          (loop2Conj G pt (G.inter γ α)))
        ((loop2Cat G pt).id₂ β) := by
    dsimp only [Strict2Cat.whiskerR, Strict2CatCore.whiskerR]
    rw [loop2Conj_hcomp G pt (G.inter γ α) ((loop2Cat G pt).id₂ (G.whiskerR₂ β (loop2Id G pt)))
          (loop2_interSrc_eq G pt γ α) (loop2_interTgt_eq G pt γ α)
          (loop2_whiskerR_conj G pt β) (loop2_whiskerR_conj G pt β) hM2 hT,
        loop2Conj_id, s2_conjEq_id]
  rw [hL, hR]

private theorem grayLoop2Braid_hexagon₂ (γ β α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    grayLoop2Braid G pt γ ((loop2Cat G pt).comp₁ β α) =
      (loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ β α γ).symm)
        ((loop2Cat G pt).vcomp ((loop2Cat G pt).hcomp ((loop2Cat G pt).id₂ β) (grayLoop2Braid G pt γ α))
          ((loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ β γ α))
            ((loop2Cat G pt).vcomp ((loop2Cat G pt).hcomp (grayLoop2Braid G pt γ β) ((loop2Cat G pt).id₂ α))
              ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).assoc₁ γ β α).symm)))) := by
  have hG6 := congrArg (loop2Conj G pt) (G.inter_comp_right γ β α)
  simp only [loop2Conj_vcomp, loop2Conj_eqToHom₂] at hG6
  unfold grayLoop2Braid
  rw [hG6]
  have hS : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.interSrc γ β) (G.whiskerL₂ (loop2Id G pt) α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ γ β) α := by
    rw [← G.toGrayCore.interSrc_comp_right γ β α, loop2_interSrc_eq, (loop2Cat G pt).assoc₁]
  have hM1 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.interTgt γ β) (G.whiskerL₂ (loop2Id G pt) α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β γ) α := by
    calc (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
            ((loop2Cat G pt).comp₁ (G.interTgt γ β) (G.whiskerL₂ (loop2Id G pt) α))) (loop2EInv G pt)
        = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) (G.interTgt γ β))
            (G.whiskerL₂ (loop2Id G pt) α)) (loop2EInv G pt) := by
            rw [← (loop2Cat G pt).assoc₁]
      _ = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁
            ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) (G.interTgt γ β)) (loop2EInv G pt))
            (loop2E G pt)) (G.whiskerL₂ (loop2Id G pt) α)) (loop2EInv G pt) := by
            rw [(loop2Cat G pt).assoc₁ ((loop2Cat G pt).comp₁ (loop2E G pt) (G.interTgt γ β))
                  (loop2EInv G pt) (loop2E G pt),
                loop2_eInv_e, (loop2Cat G pt).comp₁_id]
      _ = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β γ)
            (loop2E G pt)) (G.whiskerL₂ (loop2Id G pt) α)) (loop2EInv G pt) := by
            rw [loop2_interTgt_eq]
      _ = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β γ)
            ((loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt) (G.whiskerL₂ (loop2Id G pt) α))
              (loop2EInv G pt)) := by
            rw [(loop2Cat G pt).assoc₁ ((loop2Cat G pt).comp₁ β γ) (loop2E G pt) (G.whiskerL₂ (loop2Id G pt) α),
                (loop2Cat G pt).assoc₁]
      _ = (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ β γ) α := by rw [loop2_whiskerL_conj]
  have hM2 : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.whiskerL₂ (loop2Id G pt) β) (G.interSrc γ α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ β ((loop2Cat G pt).comp₁ γ α) := by
    rw [← G.toGrayCore.interMid_comp_right γ β α, hM1, (loop2Cat G pt).assoc₁]
  have hT : (loop2Cat G pt).comp₁ ((loop2Cat G pt).comp₁ (loop2E G pt)
      ((loop2Cat G pt).comp₁ (G.whiskerL₂ (loop2Id G pt) β) (G.interTgt γ α))) (loop2EInv G pt) =
      (loop2Cat G pt).comp₁ β ((loop2Cat G pt).comp₁ α γ) := by
    rw [G.toGrayCore.interTgt_comp_right γ β α, loop2_interTgt_eq, (loop2Cat G pt).assoc₁]
  rw [← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt γ ((loop2Cat G pt).comp₁ β α)) hT
        (loop2_interTgt_eq G pt γ ((loop2Cat G pt).comp₁ β α)),
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt γ ((loop2Cat G pt).comp₁ β α)) hM2 hT,
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt γ ((loop2Cat G pt).comp₁ β α)) hM1 hM2,
      ← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt γ ((loop2Cat G pt).comp₁ β α)) hS hM1]
  rw [s2_conjEq_eqToHom₂ (loop2Cat G pt) _ hT (loop2_interTgt_eq G pt γ ((loop2Cat G pt).comp₁ β α))
        ((loop2Cat G pt).assoc₁ β α γ).symm,
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ hM1 hM2 ((loop2Cat G pt).assoc₁ β γ α),
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interSrc_eq G pt γ ((loop2Cat G pt).comp₁ β α)) hS
        ((loop2Cat G pt).assoc₁ γ β α).symm]
  have hR : (loop2Cat G pt).conjEq hS hM1
      (loop2Conj G pt ((loop2Cat G pt).whiskerR (G.inter γ β) (G.whiskerL₂ (loop2Id G pt) α))) =
      (loop2Cat G pt).hcomp
        ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt γ β) (loop2_interTgt_eq G pt γ β)
          (loop2Conj G pt (G.inter γ β)))
        ((loop2Cat G pt).id₂ α) := by
    dsimp only [Strict2Cat.whiskerR, Strict2CatCore.whiskerR]
    rw [loop2Conj_hcomp G pt (G.inter γ β) ((loop2Cat G pt).id₂ (G.whiskerL₂ (loop2Id G pt) α))
          (loop2_interSrc_eq G pt γ β) (loop2_interTgt_eq G pt γ β)
          (loop2_whiskerL_conj G pt α) (loop2_whiskerL_conj G pt α) hS hM1,
        loop2Conj_id, s2_conjEq_id]
  have hL : (loop2Cat G pt).conjEq hM2 hT
      (loop2Conj G pt ((loop2Cat G pt).whiskerL (G.whiskerL₂ (loop2Id G pt) β) (G.inter γ α))) =
      (loop2Cat G pt).hcomp ((loop2Cat G pt).id₂ β)
        ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt γ α) (loop2_interTgt_eq G pt γ α)
          (loop2Conj G pt (G.inter γ α))) := by
    dsimp only [Strict2Cat.whiskerL, Strict2CatCore.whiskerL]
    rw [loop2Conj_hcomp G pt ((loop2Cat G pt).id₂ (G.whiskerL₂ (loop2Id G pt) β)) (G.inter γ α)
          (loop2_whiskerL_conj G pt β) (loop2_whiskerL_conj G pt β)
          (loop2_interSrc_eq G pt γ α) (loop2_interTgt_eq G pt γ α) hM2 hT,
        loop2Conj_id, s2_conjEq_id]
  rw [hR, hL]

private theorem grayLoop2Braid_unit_left (α : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).comp₁_id α))
      (grayLoop2Braid G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α) =
    (loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).id_comp₁ α) := by
  have hG3 := congrArg (loop2Conj G pt) (G.inter_id_left (loop2Id G pt) α)
  rw [loop2Conj_vcomp, loop2Conj_eqToHom₂, loop2Conj_eqToHom₂] at hG3
  have hC := congrArg ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α)
      (loop2_whiskerL_conj G pt α)) hG3
  rw [← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α)
        (loop2_interTgt_eq G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α) (loop2_whiskerL_conj G pt α)] at hC
  rw [s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interTgt_eq G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α)
        (loop2_whiskerL_conj G pt α) ((loop2Cat G pt).comp₁_id α),
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interSrc_eq G pt ((loop2Cat G pt).id₁ (loop2Id G pt)) α)
        (loop2_whiskerL_conj G pt α) ((loop2Cat G pt).id_comp₁ α)] at hC
  exact hC

private theorem grayLoop2Braid_unit_right (β : G.Hom₂ (loop2Id G pt) (loop2Id G pt)) :
    (loop2Cat G pt).vcomp ((loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).id_comp₁ β))
      (grayLoop2Braid G pt β ((loop2Cat G pt).id₁ (loop2Id G pt))) =
    (loop2Cat G pt).eqToHom₂ ((loop2Cat G pt).comp₁_id β) := by
  have hG4 := congrArg (loop2Conj G pt) (G.inter_id_right β (loop2Id G pt))
  rw [loop2Conj_vcomp, loop2Conj_eqToHom₂, loop2Conj_eqToHom₂] at hG4
  have hC := congrArg ((loop2Cat G pt).conjEq (loop2_interSrc_eq G pt β ((loop2Cat G pt).id₁ (loop2Id G pt)))
      (loop2_whiskerR_conj G pt β)) hG4
  rw [← s2_conjEq_vcomp (loop2Cat G pt) (loop2_interSrc_eq G pt β ((loop2Cat G pt).id₁ (loop2Id G pt)))
        (loop2_interTgt_eq G pt β ((loop2Cat G pt).id₁ (loop2Id G pt))) (loop2_whiskerR_conj G pt β)] at hC
  rw [s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interTgt_eq G pt β ((loop2Cat G pt).id₁ (loop2Id G pt)))
        (loop2_whiskerR_conj G pt β) ((loop2Cat G pt).id_comp₁ β),
      s2_conjEq_eqToHom₂ (loop2Cat G pt) _ (loop2_interSrc_eq G pt β ((loop2Cat G pt).id₁ (loop2Id G pt)))
        (loop2_whiskerR_conj G pt β) ((loop2Cat G pt).comp₁_id β)] at hC
  exact hC

/-- **Constructive Double Delooping of Any `GrayCategory` (`Ω²(G, pt)`):**
For every `GrayCategory` `G` and basepoint `pt : G.Obj`, the endomorphism category
of `G.id₁ pt` (objects: 2-cells `G.Hom₂ (G.id₁ pt) (G.id₁ pt)`, morphisms: 3-cells
`G.Hom₃ α β`) is a **`StrictBraidedMonoidalCat`** whose braiding is supplied by
the Gray interchanger `G.inter` (satisfying both hexagon identities from G5 & G6). -/
def grayLoop2Braided : StrictBraidedMonoidalCat where
  Obj := G.Hom₂ (G.id₁ pt) (G.id₁ pt)
  Hom α β := G.Hom₃ α β
  id α := (G.hom pt pt).id₂ α
  comp Ψ Φ := (G.hom pt pt).vcomp Ψ Φ
  id_comp Φ := (G.hom pt pt).id_vcomp Φ
  comp_id Φ := (G.hom pt pt).vcomp_id Φ
  comp_assoc Θ Ψ Φ := (G.hom pt pt).vcomp_assoc Θ Ψ Φ
  tensorObj β α := (G.hom pt pt).comp₁ β α
  tensorUnit := (G.hom pt pt).id₁ (G.id₁ pt)
  tensorHom Ψ Φ := (G.hom pt pt).hcomp Ψ Φ
  tensor_id β α := (G.hom pt pt).hcomp_id β α
  tensor_comp Ψ₂ Ψ₁ Φ₂ Φ₁ := (G.hom pt pt).interchange Ψ₂ Ψ₁ Φ₂ Φ₁
  unit_tensor α := (G.hom pt pt).id_comp₁ α
  tensor_unit β := (G.hom pt pt).comp₁_id β
  tensor_assoc γ β α := (G.hom pt pt).assoc₁ γ β α
  braid β α := grayLoop2Braid G pt β α
  braidInv β α := grayLoop2BraidInv G pt β α
  braid_inv_comp β α := grayLoop2Braid_inv_comp G pt β α
  braid_comp_inv β α := grayLoop2Braid_comp_inv G pt β α
  braid_natural Ψ Φ := grayLoop2Braid_natural G pt Ψ Φ
  eqToHom h := (G.hom pt pt).eqToHom₂ h
  eqToHom_refl _ := rfl
  hexagon₁ γ β α := grayLoop2Braid_hexagon₁ G pt γ β α
  hexagon₂ γ β α := grayLoop2Braid_hexagon₂ G pt γ β α
  braid_unit_left α := grayLoop2Braid_unit_left G pt α
  braid_unit_right β := grayLoop2Braid_unit_right G pt β

end GrayLoop2

/-! ## Section 4: Constructive `Biequivalence` 2-Cell Bijection & Braiding Pullback -/

section BicategoryAdjHom2

/-- Left cancellation of an internal adjoint equivalence `(l, r, η, ε)` on 2-cells in a `Bicategory`. -/
private def bicatAdjLeftL (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (η : B.Hom2 (B.id₁ b) (B.comp₁ r l)) (f : B.Hom a b) :
    B.Hom2 f (B.comp₁ r (B.comp₁ l f)) :=
  B.vcomp (B.assocHom r l f) (B.vcomp (B.hcomp η (B.id₂ f)) (B.leftUnitorInv f))

private def bicatAdjLeftLInv (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (ηInv : B.Hom2 (B.comp₁ r l) (B.id₁ b)) (f : B.Hom a b) :
    B.Hom2 (B.comp₁ r (B.comp₁ l f)) f :=
  B.vcomp (B.leftUnitorHom f) (B.vcomp (B.hcomp ηInv (B.id₂ f)) (B.assocInv r l f))

private theorem bicatAdjLeft_inv_hom (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (η : B.Hom2 (B.id₁ b) (B.comp₁ r l)) (ηInv : B.Hom2 (B.comp₁ r l) (B.id₁ b))
    (hη : B.vcomp ηInv η = B.id₂ (B.id₁ b)) (f : B.Hom a b) :
    B.vcomp (bicatAdjLeftLInv B l r ηInv f) (bicatAdjLeftL B l r η f) = B.id₂ f := by
  unfold bicatAdjLeftLInv bicatAdjLeftL
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv r l f) (B.assocHom r l f), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp ηInv (B.id₂ f)) (B.hcomp η (B.id₂ f)),
      B.interchange, hη, B.id_vcomp, B.hcomp_id, B.id_vcomp, B.leftUnitor_hom_inv]

private theorem bicatAdjLeft_natural (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (η : B.Hom2 (B.id₁ b) (B.comp₁ r l)) {f g : B.Hom a b} (α : B.Hom2 f g) :
    B.vcomp (B.hcomp (B.id₂ r) (B.hcomp (B.id₂ l) α)) (bicatAdjLeftL B l r η f) =
      B.vcomp (bicatAdjLeftL B l r η g) α := by
  unfold bicatAdjLeftL
  rw [← B.vcomp_assoc, B.assoc_natural (B.id₂ r) (B.id₂ l) α, B.hcomp_id,
      B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ r l)) α),
      B.interchange, B.id_vcomp, B.vcomp_id,
      ← B.vcomp_id η, ← B.id_vcomp α, ← B.interchange,
      B.vcomp_assoc, B.leftUnitorInv_natural α]
  simp only [B.vcomp_assoc, B.id_vcomp, B.vcomp_id]

private def bicatAdjLeftR (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c)) (u : B.Hom a c) :
    B.Hom2 (B.comp₁ l (B.comp₁ r u)) u :=
  B.vcomp (B.leftUnitorHom u) (B.vcomp (B.hcomp ε (B.id₂ u)) (B.assocInv l r u))

private def bicatAdjLeftRInv (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (εInv : B.Hom2 (B.id₁ c) (B.comp₁ l r)) (u : B.Hom a c) :
    B.Hom2 u (B.comp₁ l (B.comp₁ r u)) :=
  B.vcomp (B.assocHom l r u) (B.vcomp (B.hcomp εInv (B.id₂ u)) (B.leftUnitorInv u))

private theorem bicatAdjLeftR_hom_inv (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c)) (εInv : B.Hom2 (B.id₁ c) (B.comp₁ l r))
    (hε : B.vcomp ε εInv = B.id₂ (B.id₁ c)) (u : B.Hom a c) :
    B.vcomp (bicatAdjLeftR B l r ε u) (bicatAdjLeftRInv B l r εInv u) = B.id₂ u := by
  unfold bicatAdjLeftR bicatAdjLeftRInv
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv l r u) (B.assocHom l r u), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp ε (B.id₂ u)) (B.hcomp εInv (B.id₂ u)),
      B.interchange, hε, B.id_vcomp, B.hcomp_id, B.id_vcomp, B.leftUnitor_hom_inv]

private theorem bicatAdjLeftR_inv_hom (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c)) (εInv : B.Hom2 (B.id₁ c) (B.comp₁ l r))
    (hε : B.vcomp εInv ε = B.id₂ (B.comp₁ l r)) (u : B.Hom a c) :
    B.vcomp (bicatAdjLeftRInv B l r εInv u) (bicatAdjLeftR B l r ε u) =
      B.id₂ (B.comp₁ l (B.comp₁ r u)) := by
  unfold bicatAdjLeftR bicatAdjLeftRInv
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.leftUnitorInv u) (B.leftUnitorHom u), B.leftUnitor_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp εInv (B.id₂ u)) (B.hcomp ε (B.id₂ u)),
      B.interchange, hε, B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv]

private theorem bicatAdjLeftR_natural (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c)) {u v : B.Hom a c} (Δ : B.Hom2 u v) :
    B.vcomp Δ (bicatAdjLeftR B l r ε u) =
      B.vcomp (bicatAdjLeftR B l r ε v) (B.hcomp (B.id₂ l) (B.hcomp (B.id₂ r) Δ)) := by
  unfold bicatAdjLeftR
  rw [← B.vcomp_assoc, B.leftUnitor_natural Δ, B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ c)) Δ) (B.hcomp ε (B.id₂ u)),
      B.interchange, B.id_vcomp, B.vcomp_id,
      ← B.vcomp_id ε, ← B.id_vcomp Δ, ← B.interchange,
      B.vcomp_assoc, ← B.hcomp_id l r, B.assocInv_natural (B.id₂ l) (B.id₂ r) Δ]
  simp only [B.hcomp_id, B.vcomp_assoc, B.id_vcomp, B.vcomp_id]

/-- Whiskering the left adjoint triangle identity on the right by `f` gives
`bicatAdjLeftR (comp₁ l f) ∘ (id_l ⋆ bicatAdjLeftL f) = id₂ (comp₁ l f)`. -/
private theorem bicatAdjLeft_triangle (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (η : B.Hom2 (B.id₁ b) (B.comp₁ r l)) (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c))
    (htri : B.vcomp (B.leftUnitorHom l)
      (B.vcomp (B.hcomp ε (B.id₂ l))
        (B.vcomp (B.assocInv l r l)
          (B.vcomp (B.hcomp (B.id₂ l) η) (B.rightUnitorInv l)))) = B.id₂ l)
    (f : B.Hom a b) :
    B.vcomp (bicatAdjLeftR B l r ε (B.comp₁ l f))
      (B.hcomp (B.id₂ l) (bicatAdjLeftL B l r η f)) = B.id₂ (B.comp₁ l f) := by
  unfold bicatAdjLeftR bicatAdjLeftL
  have h1 : B.hcomp (B.id₂ l) (B.vcomp (B.assocHom r l f) (B.vcomp (B.hcomp η (B.id₂ f)) (B.leftUnitorInv f))) =
      B.vcomp (B.hcomp (B.id₂ l) (B.assocHom r l f))
        (B.vcomp (B.hcomp (B.id₂ l) (B.hcomp η (B.id₂ f))) (B.hcomp (B.id₂ l) (B.leftUnitorInv f))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [h1]
  simp only [B.vcomp_assoc]
  -- Replace `B.leftUnitorHom (B.comp₁ l f)` using Kelly's lemma `B.leftUnitor_comp`
  rw [B.leftUnitor_comp l f]
  simp only [B.vcomp_assoc]
  -- Push `B.assocInv (B.id₁ c) l f` past `B.hcomp ε (B.id₂ (B.comp₁ l f))`
  rw [← B.vcomp_assoc (B.assocInv (B.id₁ c) l f) (B.hcomp ε (B.id₂ (B.comp₁ l f))),
      ← B.hcomp_id l f, ← B.assocInv_natural ε (B.id₂ l) (B.id₂ f)]
  simp only [B.vcomp_assoc]
  -- Collapse `assocInv (comp₁ l r) l f ∘ assocInv l r (comp₁ l f) ∘ (id_l ⋆ assocHom r l f)` via `pentagon l r l f`
  have hp : B.vcomp (B.assocInv (B.comp₁ l r) l f)
      (B.vcomp (B.assocInv l r (B.comp₁ l f)) (B.hcomp (B.id₂ l) (B.assocHom r l f))) =
      B.vcomp (B.hcomp (B.assocInv l r l) (B.id₂ f)) (B.assocInv l (B.comp₁ r l) f) := by
    have h0 := B.pentagon_inv l r l f
    have h2 := congrArg (fun z => B.vcomp z (B.hcomp (B.id₂ l) (B.assocHom r l f))) h0
    simp only [B.vcomp_assoc] at h2
    rw [B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.vcomp_id] at h2
    exact h2.symm
  rw [← B.vcomp_assoc (B.assocInv l r (B.comp₁ l f)) (B.hcomp (B.id₂ l) (B.assocHom r l f)),
      ← B.vcomp_assoc (B.assocInv (B.comp₁ l r) l f), hp]
  simp only [B.vcomp_assoc]
  -- Push `assocInv l (comp₁ r l) f` past `id_l ⋆ (η ⋆ id_f)`
  rw [← B.vcomp_assoc (B.assocInv l (B.comp₁ r l) f) (B.hcomp (B.id₂ l) (B.hcomp η (B.id₂ f))),
      ← B.assocInv_natural (B.id₂ l) η (B.id₂ f)]
  simp only [B.vcomp_assoc]
  -- Replace `assocInv l (id₁ b) f ∘ (id_l ⋆ leftUnitorInv f)` using `B.triangle l f`
  have htri_inv : B.vcomp (B.assocInv l (B.id₁ b) f) (B.hcomp (B.id₂ l) (B.leftUnitorInv f)) =
      B.hcomp (B.rightUnitorInv l) (B.id₂ f) := by
    have ht := B.triangle l f
    have ht1 := congrArg (fun z => B.vcomp (B.vcomp (B.assocInv l (B.id₁ b) f)
      (B.hcomp (B.id₂ l) (B.leftUnitorInv f))) (B.vcomp z (B.hcomp (B.rightUnitorInv l) (B.id₂ f)))) ht
    rw [B.interchange, B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.vcomp_id] at ht1
    simp only [B.vcomp_assoc] at ht1
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ l) (B.leftUnitorInv f)) (B.hcomp (B.id₂ l) (B.leftUnitorHom f)),
        B.interchange, B.id_vcomp, B.leftUnitor_inv_hom, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocInv l (B.id₁ b) f) (B.assocHom l (B.id₁ b) f),
        B.assoc_inv_hom, B.id_vcomp] at ht1
    exact ht1.symm
  rw [htri_inv]
  -- Collapse all 5 `hcomp _ (id₂ f)` terms into `hcomp (triangle_left) (id₂ f)`!
  rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
      B.interchange, B.id_vcomp, htri, B.hcomp_id]

/-- Left whiskering by a left adjoint equivalence `l` has a constructive two-sided inverse
`Δ ↦ bicatAdjLeftLInv g ∘ (id_r ⋆ Δ) ∘ bicatAdjLeftL f`. -/
private theorem bicatAdjLeft_whiskerL_inv (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom b c) (r : B.Hom c b)
    (η : B.Hom2 (B.id₁ b) (B.comp₁ r l)) (ηInv : B.Hom2 (B.comp₁ r l) (B.id₁ b))
    (hη : B.vcomp ηInv η = B.id₂ (B.id₁ b))
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ c)) (εInv : B.Hom2 (B.id₁ c) (B.comp₁ l r))
    (hε1 : B.vcomp ε εInv = B.id₂ (B.id₁ c)) (hε2 : B.vcomp εInv ε = B.id₂ (B.comp₁ l r))
    (htri : B.vcomp (B.leftUnitorHom l)
      (B.vcomp (B.hcomp ε (B.id₂ l))
        (B.vcomp (B.assocInv l r l)
          (B.vcomp (B.hcomp (B.id₂ l) η) (B.rightUnitorInv l)))) = B.id₂ l)
    {f g : B.Hom a b} (Δ : B.Hom2 (B.comp₁ l f) (B.comp₁ l g)) :
    B.hcomp (B.id₂ l)
      (B.vcomp (bicatAdjLeftLInv B l r ηInv g)
        (B.vcomp (B.hcomp (B.id₂ r) Δ) (bicatAdjLeftL B l r η f))) = Δ := by
  have hL : ∀ (x : B.Hom a b),
      B.hcomp (B.id₂ l) (bicatAdjLeftL B l r η x) = bicatAdjLeftRInv B l r εInv (B.comp₁ l x) := by
    intro x
    have ht := bicatAdjLeft_triangle B l r η ε htri x
    have h1 := congrArg (B.vcomp (bicatAdjLeftRInv B l r εInv (B.comp₁ l x))) ht
    rw [← B.vcomp_assoc, bicatAdjLeftR_inv_hom B l r ε εInv hε2, B.id_vcomp, B.vcomp_id] at h1
    exact h1
  have hLInv : ∀ (x : B.Hom a b),
      B.hcomp (B.id₂ l) (bicatAdjLeftLInv B l r ηInv x) = bicatAdjLeftR B l r ε (B.comp₁ l x) := by
    intro x
    have h1 := congrArg (B.hcomp (B.id₂ l)) (bicatAdjLeft_inv_hom B l r η ηInv hη x)
    rw [B.hcomp_id, ← B.id_vcomp (B.id₂ l), ← B.interchange, hL x] at h1
    have h2 := congrArg (fun z => B.vcomp z (bicatAdjLeftR B l r ε (B.comp₁ l x))) h1
    rw [B.vcomp_assoc, bicatAdjLeftR_inv_hom B l r ε εInv hε2, B.vcomp_id, B.id_vcomp] at h2
    exact h2
  have hDist : B.hcomp (B.id₂ l)
      (B.vcomp (bicatAdjLeftLInv B l r ηInv g)
        (B.vcomp (B.hcomp (B.id₂ r) Δ) (bicatAdjLeftL B l r η f))) =
      B.vcomp (B.hcomp (B.id₂ l) (bicatAdjLeftLInv B l r ηInv g))
        (B.vcomp (B.hcomp (B.id₂ l) (B.hcomp (B.id₂ r) Δ))
          (B.hcomp (B.id₂ l) (bicatAdjLeftL B l r η f))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hDist, hLInv g, hL f, ← B.vcomp_assoc, ← bicatAdjLeftR_natural B l r ε Δ,
      B.vcomp_assoc, bicatAdjLeftR_hom_inv B l r ε εInv hε1, B.vcomp_id]

/-- Right whiskering by a left adjoint equivalence `l : a → b` is injective on 2-cells. -/
private theorem bicatAdjRight_whiskerR_injective (B : Bicategory) {a b c : B.Obj}
    (l : B.Hom a b) (r : B.Hom b a)
    (ε : B.Hom2 (B.comp₁ l r) (B.id₁ b)) (εInv : B.Hom2 (B.id₁ b) (B.comp₁ l r))
    (hε : B.vcomp ε εInv = B.id₂ (B.id₁ b))
    {f g : B.Hom b c} {α β : B.Hom2 f g}
    (h : B.hcomp α (B.id₂ l) = B.hcomp β (B.id₂ l)) : α = β := by
  have h1 := congrArg (fun z => B.hcomp z (B.id₂ r)) h
  have conj : ∀ (γ : B.Hom2 f g),
      B.vcomp (B.rightUnitorHom g)
        (B.vcomp (B.hcomp (B.id₂ g) ε)
          (B.vcomp (B.assocHom g l r)
            (B.vcomp (B.hcomp (B.hcomp γ (B.id₂ l)) (B.id₂ r))
              (B.vcomp (B.assocInv f l r)
                (B.vcomp (B.hcomp (B.id₂ f) εInv) (B.rightUnitorInv f)))))) = γ := by
    intro γ
    rw [← B.vcomp_assoc (B.assocHom g l r), ← B.assoc_natural γ (B.id₂ l) (B.id₂ r),
        B.hcomp_id, B.vcomp_assoc,
        ← B.vcomp_assoc (B.assocHom f l r) (B.assocInv f l r), B.assoc_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ g) ε), B.interchange, B.id_vcomp, B.vcomp_id,
        ← B.vcomp_id γ, ← B.id_vcomp ε, ← B.interchange,
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ f) ε) (B.hcomp (B.id₂ f) εInv),
        B.interchange, B.id_vcomp, hε, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc, ← B.rightUnitor_natural γ, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id]
  have h2 := (conj α).symm.trans ((congrArg (fun z =>
    B.vcomp (B.rightUnitorHom g)
      (B.vcomp (B.hcomp (B.id₂ g) ε)
        (B.vcomp (B.assocHom g l r)
          (B.vcomp z
            (B.vcomp (B.assocInv f l r)
              (B.vcomp (B.hcomp (B.id₂ f) εInv) (B.rightUnitorInv f))))))) h1).trans (conj β))
  exact h2

/-- Constructive two-sided inverse to `(e.invFun.comp e.toFun).mapHom2` for any
`PseudonaturalAdjointEquiv (Pseudofunctor.id B) F`. -/
def psNatAdjEquivHom2Inv {B : Bicategory} {F : Pseudofunctor B B}
    (u : PseudonaturalAdjointEquiv (Pseudofunctor.id B) F)
    {a b : B.Obj} {f g : B.Hom a b}
    (Θ : B.Hom2 (F.mapHom f) (F.mapHom g)) : B.Hom2 f g :=
  B.vcomp (bicatAdjLeftLInv B (u.toFun.app b) (u.invFun.app b) (u.unit.inv.app b) g)
    (B.vcomp (B.hcomp (B.id₂ (u.invFun.app b))
      (B.vcomp (u.toFun.natInv g)
        (B.vcomp (B.hcomp Θ (B.id₂ (u.toFun.app a))) (u.toFun.natHom f))))
      (bicatAdjLeftL B (u.toFun.app b) (u.invFun.app b) (u.unit.hom.app b) f))

theorem psNatAdjEquivHom2Inv_left {B : Bicategory} {F : Pseudofunctor B B}
    (u : PseudonaturalAdjointEquiv (Pseudofunctor.id B) F)
    {a b : B.Obj} {f g : B.Hom a b} (α : B.Hom2 f g) :
    psNatAdjEquivHom2Inv u (F.mapHom2 α) = α := by
  unfold psNatAdjEquivHom2Inv
  have hNat : B.vcomp (u.toFun.natInv g)
      (B.vcomp (B.hcomp (F.mapHom2 α) (B.id₂ (u.toFun.app a))) (u.toFun.natHom f)) =
      B.hcomp (B.id₂ (u.toFun.app b)) α := by
    rw [u.toFun.nat_naturality α, ← B.vcomp_assoc, u.toFun.nat_inv_hom g, B.id_vcomp]
  rw [hNat,
      bicatAdjLeft_natural B (u.toFun.app b) (u.invFun.app b) (u.unit.hom.app b) α,
      ← B.vcomp_assoc, bicatAdjLeft_inv_hom B (u.toFun.app b) (u.invFun.app b)
        (u.unit.hom.app b) (u.unit.inv.app b) (u.unit.inv_hom b) g, B.id_vcomp]

theorem psNatAdjEquivHom2Inv_right {B : Bicategory} {F : Pseudofunctor B B}
    (u : PseudonaturalAdjointEquiv (Pseudofunctor.id B) F)
    {a b : B.Obj} {f g : B.Hom a b} (Θ : B.Hom2 (F.mapHom f) (F.mapHom g)) :
    F.mapHom2 (psNatAdjEquivHom2Inv u Θ) = Θ := by
  apply bicatAdjRight_whiskerR_injective B (u.toFun.app a) (u.invFun.app a)
    (u.counit.hom.app a) (u.counit.inv.app a) (u.counit.hom_inv a)
  have hNat := u.toFun.nat_naturality (psNatAdjEquivHom2Inv u Θ)
  have h1 := congrArg (fun z => B.vcomp z (u.toFun.natInv f)) hNat
  rw [B.vcomp_assoc, u.toFun.nat_hom_inv f, B.vcomp_id] at h1
  rw [h1]
  unfold psNatAdjEquivHom2Inv
  rw [bicatAdjLeft_whiskerL_inv B (u.toFun.app b) (u.invFun.app b)
        (u.unit.hom.app b) (u.unit.inv.app b) (u.unit.inv_hom b)
        (u.counit.hom.app b) (u.counit.inv.app b) (u.counit.hom_inv b) (u.counit.inv_hom b)
        (u.triangle_left b)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (u.toFun.natHom g) (u.toFun.natInv g), u.toFun.nat_hom_inv g, B.id_vcomp,
      u.toFun.nat_hom_inv f, B.vcomp_id]

/-- **Constructive 2-Cell Inverse of Any `Biequivalence`:**
Every `e : Biequivalence B C` has an explicit constructive inverse
`hom2Inv : C.Hom2 (e.toFun.mapHom f) (e.toFun.mapHom g) → B.Hom2 f g`
to `e.toFun.mapHom2`, using zero `Classical.choice`. -/
def biequivHom2Inv {B C : Bicategory} (e : Biequivalence B C)
    {a b : B.Obj} {f g : B.Hom a b}
    (Ψ : C.Hom2 (e.toFun.mapHom f) (e.toFun.mapHom g)) : B.Hom2 f g :=
  psNatAdjEquivHom2Inv e.unit (e.invFun.mapHom2 Ψ)

/-- Left inverse: `biequivHom2Inv e (e.toFun.mapHom2 α) = α`. -/
theorem biequivHom2Inv_map {B C : Bicategory} (e : Biequivalence B C)
    {a b : B.Obj} {f g : B.Hom a b} (α : B.Hom2 f g) :
    biequivHom2Inv e (e.toFun.mapHom2 α) = α :=
  psNatAdjEquivHom2Inv_left e.unit α

/-- Every `Biequivalence` is constructively faithful (injective on 2-cells). -/
theorem biequiv_mapHom2_injective {B C : Bicategory} (e : Biequivalence B C)
    {a b : B.Obj} {f g : B.Hom a b} {α β : B.Hom2 f g}
    (h : e.toFun.mapHom2 α = e.toFun.mapHom2 β) : α = β := by
  have h1 := congrArg (biequivHom2Inv e) h
  rw [biequivHom2Inv_map, biequivHom2Inv_map] at h1
  exact h1

/-- Right inverse: `e.toFun.mapHom2 (biequivHom2Inv e Ψ) = Ψ`. -/
theorem biequiv_map_hom2Inv {B C : Bicategory} (e : Biequivalence B C)
    {a b : B.Obj} {f g : B.Hom a b}
    (Ψ : C.Hom2 (e.toFun.mapHom f) (e.toFun.mapHom g)) :
    e.toFun.mapHom2 (biequivHom2Inv e Ψ) = Ψ := by
  apply biequiv_mapHom2_injective e.symm
  exact psNatAdjEquivHom2Inv_right e.unit (e.invFun.mapHom2 Ψ)

end BicategoryAdjHom2

/-! ### Constructive Pullback of Braided Monoidal Structure Along a Fully Faithful Strong Monoidal Functor -/

/-- A weak monoidal category (prior to braiding). -/
structure MonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  tensorObj : Obj → Obj → Obj
  tensorUnit : Obj
  tensorHom : ∀ {x₁ x₂ y₁ y₂ : Obj}, Hom x₁ x₂ → Hom y₁ y₂ →
    Hom (tensorObj x₁ y₁) (tensorObj x₂ y₂)
  tensor_id : ∀ (x y : Obj), tensorHom (id x) (id y) = id (tensorObj x y)
  tensor_comp : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : Obj}
    (f₂ : Hom x₂ x₃) (f₁ : Hom x₁ x₂) (g₂ : Hom y₂ y₃) (g₁ : Hom y₁ y₂),
    comp (tensorHom f₂ g₂) (tensorHom f₁ g₁) = tensorHom (comp f₂ f₁) (comp g₂ g₁)
  assocHom : ∀ (x y z : Obj), Hom (tensorObj (tensorObj x y) z) (tensorObj x (tensorObj y z))
  assocInv : ∀ (x y z : Obj), Hom (tensorObj x (tensorObj y z)) (tensorObj (tensorObj x y) z)
  assoc_inv_hom : ∀ (x y z : Obj), comp (assocInv x y z) (assocHom x y z) = id _
  assoc_hom_inv : ∀ (x y z : Obj), comp (assocHom x y z) (assocInv x y z) = id _
  assoc_natural : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : Obj}
    (f : Hom x₁ x₂) (g : Hom y₁ y₂) (h : Hom z₁ z₂),
    comp (tensorHom f (tensorHom g h)) (assocHom x₁ y₁ z₁) =
      comp (assocHom x₂ y₂ z₂) (tensorHom (tensorHom f g) h)
  leftUnitorHom : ∀ (x : Obj), Hom (tensorObj tensorUnit x) x
  leftUnitorInv : ∀ (x : Obj), Hom x (tensorObj tensorUnit x)
  leftUnitor_inv_hom : ∀ (x : Obj), comp (leftUnitorInv x) (leftUnitorHom x) = id _
  leftUnitor_hom_inv : ∀ (x : Obj), comp (leftUnitorHom x) (leftUnitorInv x) = id _
  leftUnitor_natural : ∀ {x y : Obj} (f : Hom x y),
    comp f (leftUnitorHom x) = comp (leftUnitorHom y) (tensorHom (id tensorUnit) f)
  rightUnitorHom : ∀ (x : Obj), Hom (tensorObj x tensorUnit) x
  rightUnitorInv : ∀ (x : Obj), Hom x (tensorObj x tensorUnit)
  rightUnitor_inv_hom : ∀ (x : Obj), comp (rightUnitorInv x) (rightUnitorHom x) = id _
  rightUnitor_hom_inv : ∀ (x : Obj), comp (rightUnitorHom x) (rightUnitorInv x) = id _
  rightUnitor_natural : ∀ {x y : Obj} (f : Hom x y),
    comp f (rightUnitorHom x) = comp (rightUnitorHom y) (tensorHom f (id tensorUnit))
  pentagon : ∀ (w x y z : Obj),
    comp (tensorHom (id w) (assocHom x y z))
      (comp (assocHom w (tensorObj x y) z) (tensorHom (assocHom w x y) (id z))) =
    comp (assocHom w x (tensorObj y z)) (assocHom (tensorObj w x) y z)
  triangle : ∀ (x y : Obj),
    comp (tensorHom (id x) (leftUnitorHom y)) (assocHom x tensorUnit y) =
      tensorHom (rightUnitorHom x) (id y)

/-- A constructive **fully faithful strong monoidal functor** from a weak `MonoidalCat` `M`
into a `StrictBraidedMonoidalCat` `N`. -/
structure FFStrongMonoidalToStrict (M : MonoidalCat) (N : StrictBraidedMonoidalCat) where
  mapObj : M.Obj → N.Obj
  mapHom : ∀ {x y : M.Obj}, M.Hom x y → N.Hom (mapObj x) (mapObj y)
  invHom : ∀ {x y : M.Obj}, N.Hom (mapObj x) (mapObj y) → M.Hom x y
  inv_map : ∀ {x y : M.Obj} (f : M.Hom x y), invHom (mapHom f) = f
  map_inv : ∀ {x y : M.Obj} (g : N.Hom (mapObj x) (mapObj y)), mapHom (invHom g) = g
  map_id : ∀ (x : M.Obj), mapHom (M.id x) = N.id (mapObj x)
  map_comp : ∀ {x y z : M.Obj} (g : M.Hom y z) (f : M.Hom x y),
    mapHom (M.comp g f) = N.comp (mapHom g) (mapHom f)

  /-- Strong monoidal compositor `μ_{x, y} : E(x) ⊗ E(y) ≅ E(x ⊗ y)`. -/
  μHom : ∀ (x y : M.Obj), N.Hom (N.tensorObj (mapObj x) (mapObj y)) (mapObj (M.tensorObj x y))
  μInv : ∀ (x y : M.Obj), N.Hom (mapObj (M.tensorObj x y)) (N.tensorObj (mapObj x) (mapObj y))
  μ_inv_hom : ∀ (x y : M.Obj), N.comp (μInv x y) (μHom x y) = N.id _
  μ_hom_inv : ∀ (x y : M.Obj), N.comp (μHom x y) (μInv x y) = N.id _
  μ_natural : ∀ {x₁ x₂ y₁ y₂ : M.Obj} (f : M.Hom x₁ x₂) (g : M.Hom y₁ y₂),
    N.comp (mapHom (M.tensorHom f g)) (μHom x₁ y₁) =
      N.comp (μHom x₂ y₂) (N.tensorHom (mapHom f) (mapHom g))

  /-- Monoidal associativity coherence of `μ`:
  `E(α^M_{x,y,z}) ∘ μ_{x⊗y, z} ∘ (μ_{x,y} ⊗ id) = μ_{x, y⊗z} ∘ (id ⊗ μ_{y,z}) ∘ eqToHom(tensor_assoc)`. -/
  map_assoc : ∀ (x y z : M.Obj),
    N.comp (mapHom (M.assocHom x y z))
      (N.comp (μHom (M.tensorObj x y) z) (N.tensorHom (μHom x y) (N.id (mapObj z)))) =
    N.comp (μHom x (M.tensorObj y z))
      (N.comp (N.tensorHom (N.id (mapObj x)) (μHom y z))
        (N.eqToHom (N.tensor_assoc (mapObj x) (mapObj y) (mapObj z))))

section PullbackBraiding

variable {M : MonoidalCat} {N : StrictBraidedMonoidalCat} (E : FFStrongMonoidalToStrict M N)

private theorem ff_injective {x y : M.Obj} {f g : M.Hom x y}
    (h : E.mapHom f = E.mapHom g) : f = g := by
  have h1 := congrArg E.invHom h
  rw [E.inv_map, E.inv_map] at h1
  exact h1

private theorem ff_μInv_natural {x₁ x₂ y₁ y₂ : M.Obj} (f : M.Hom x₁ x₂) (g : M.Hom y₁ y₂) :
    N.comp (N.tensorHom (E.mapHom f) (E.mapHom g)) (E.μInv x₁ y₁) =
      N.comp (E.μInv x₂ y₂) (E.mapHom (M.tensorHom f g)) := by
  have h := E.μ_natural f g
  have h1 := congrArg (N.comp (E.μInv x₂ y₂)) h
  rw [← N.comp_assoc (E.μInv x₂ y₂) (E.μHom x₂ y₂), E.μ_inv_hom, N.id_comp] at h1
  have h2 := congrArg (fun z => N.comp z (E.μInv x₁ y₁)) h1
  rw [N.comp_assoc, N.comp_assoc, E.μ_hom_inv, N.comp_id] at h2
  exact h2.symm

private theorem ff_eqToHom_inv {u v : N.Obj} (p : u = v) :
    N.comp (N.eqToHom p.symm) (N.eqToHom p) = N.id u := by
  cases p; rw [N.eqToHom_refl, N.id_comp]

private theorem ff_map_assocHom_eq (x y z : M.Obj) :
    E.mapHom (M.assocHom x y z) =
      N.comp (E.μHom x (M.tensorObj y z))
        (N.comp (N.tensorHom (N.id (E.mapObj x)) (E.μHom y z))
          (N.comp (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z)))
            (N.comp (N.tensorHom (E.μInv x y) (N.id (E.mapObj z)))
              (E.μInv (M.tensorObj x y) z)))) := by
  have h := congrArg (fun w => N.comp w (N.comp (N.tensorHom (E.μInv x y) (N.id (E.mapObj z)))
    (E.μInv (M.tensorObj x y) z))) (E.map_assoc x y z)
  simp only [N.comp_assoc] at h
  rw [← N.comp_assoc (N.tensorHom (E.μHom x y) (N.id (E.mapObj z)))
        (N.tensorHom (E.μInv x y) (N.id (E.mapObj z))),
      N.tensor_comp, E.μ_hom_inv, N.id_comp, N.tensor_id, N.id_comp,
      E.μ_hom_inv, N.comp_id] at h
  exact h

private theorem ff_map_assocInv_eq (x y z : M.Obj) :
    E.mapHom (M.assocInv x y z) =
      N.comp (E.μHom (M.tensorObj x y) z)
        (N.comp (N.tensorHom (E.μHom x y) (N.id (E.mapObj z)))
          (N.comp (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z)).symm)
            (N.comp (N.tensorHom (N.id (E.mapObj x)) (E.μInv y z))
              (E.μInv x (M.tensorObj y z))))) := by
  have h := congrArg (fun w => N.comp (E.μHom (M.tensorObj x y) z)
    (N.comp (N.tensorHom (E.μHom x y) (N.id (E.mapObj z)))
      (N.comp (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z)).symm)
        (N.comp (N.tensorHom (N.id (E.mapObj x)) (E.μInv y z))
          (N.comp (E.μInv x (M.tensorObj y z)) w))))) (ff_map_assocHom_eq E x y z)
  -- Easier: show `RHS ∘ E(assocHom) = id`, then compose on right with `E(assocInv)`!
  clear h
  have hL : N.comp
      (N.comp (E.μHom (M.tensorObj x y) z)
        (N.comp (N.tensorHom (E.μHom x y) (N.id (E.mapObj z)))
          (N.comp (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z)).symm)
            (N.comp (N.tensorHom (N.id (E.mapObj x)) (E.μInv y z))
              (E.μInv x (M.tensorObj y z))))))
      (E.mapHom (M.assocHom x y z)) = N.id _ := by
    rw [ff_map_assocHom_eq E x y z]
    simp only [N.comp_assoc]
    rw [← N.comp_assoc (E.μInv x (M.tensorObj y z)) (E.μHom x (M.tensorObj y z)),
        E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.tensorHom (N.id (E.mapObj x)) (E.μInv y z))
          (N.tensorHom (N.id (E.mapObj x)) (E.μHom y z)),
        N.tensor_comp, N.id_comp, E.μ_inv_hom, N.tensor_id, N.id_comp,
        ← N.comp_assoc (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z)).symm)
          (N.eqToHom (N.tensor_assoc (E.mapObj x) (E.mapObj y) (E.mapObj z))),
        ff_eqToHom_inv, N.id_comp,
        ← N.comp_assoc (N.tensorHom (E.μHom x y) (N.id (E.mapObj z)))
          (N.tensorHom (E.μInv x y) (N.id (E.mapObj z))),
        N.tensor_comp, E.μ_hom_inv, N.id_comp, N.tensor_id, N.id_comp, E.μ_hom_inv]
  have hR := congrArg (fun w => N.comp w (E.mapHom (M.assocInv x y z))) hL
  rw [N.comp_assoc, ← E.map_comp, M.assoc_hom_inv, E.map_id, N.comp_id, N.id_comp] at hR
  exact hR.symm

private theorem ff_map_tensorHom_eq {x₁ x₂ y₁ y₂ : M.Obj} (f : M.Hom x₁ x₂) (g : M.Hom y₁ y₂) :
    E.mapHom (M.tensorHom f g) =
      N.comp (E.μHom x₂ y₂) (N.comp (N.tensorHom (E.mapHom f) (E.mapHom g)) (E.μInv x₁ y₁)) := by
  have h := congrArg (fun w => N.comp w (E.μInv x₁ y₁)) (E.μ_natural f g)
  rw [N.comp_assoc, E.μ_hom_inv, N.comp_id, N.comp_assoc] at h
  exact h

/-- **Constructive Braiding Pullback Theorem (`pullbackBraiding`):**
Given a weak monoidal category `M`, a `StrictBraidedMonoidalCat` `N`, and a
constructive fully faithful strong monoidal functor `E : M → N`, `M` inherits a
full `BraidedMonoidalCat` structure whose braiding and both weak hexagon
identities are pulled back from `N`. -/
def pullbackBraiding : BraidedMonoidalCat where
  Obj := M.Obj
  Hom := M.Hom
  id := M.id
  comp := M.comp
  id_comp := M.id_comp
  comp_id := M.comp_id
  comp_assoc := M.comp_assoc
  tensorObj := M.tensorObj
  tensorUnit := M.tensorUnit
  tensorHom := M.tensorHom
  tensor_id := M.tensor_id
  tensor_comp := M.tensor_comp
  assocHom := M.assocHom
  assocInv := M.assocInv
  assoc_inv_hom := M.assoc_inv_hom
  assoc_hom_inv := M.assoc_hom_inv
  assoc_natural := M.assoc_natural
  leftUnitorHom := M.leftUnitorHom
  leftUnitorInv := M.leftUnitorInv
  leftUnitor_inv_hom := M.leftUnitor_inv_hom
  leftUnitor_hom_inv := M.leftUnitor_hom_inv
  leftUnitor_natural := M.leftUnitor_natural
  rightUnitorHom := M.rightUnitorHom
  rightUnitorInv := M.rightUnitorInv
  rightUnitor_inv_hom := M.rightUnitor_inv_hom
  rightUnitor_hom_inv := M.rightUnitor_hom_inv
  rightUnitor_natural := M.rightUnitor_natural
  pentagon := M.pentagon
  triangle := M.triangle
  braid x y := E.invHom (N.comp (E.μHom y x) (N.comp (N.braid (E.mapObj x) (E.mapObj y)) (E.μInv x y)))
  braidInv x y := E.invHom (N.comp (E.μHom x y) (N.comp (N.braidInv (E.mapObj x) (E.mapObj y)) (E.μInv y x)))
  braid_inv_hom x y := by
    apply ff_injective E
    rw [E.map_comp, E.map_inv, E.map_inv, E.map_id]
    simp only [N.comp_assoc]
    rw [← N.comp_assoc (E.μInv y x) (E.μHom y x), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.braidInv (E.mapObj x) (E.mapObj y)) (N.braid (E.mapObj x) (E.mapObj y)),
        N.braid_inv_comp, N.id_comp, E.μ_hom_inv]
  braid_hom_inv x y := by
    apply ff_injective E
    rw [E.map_comp, E.map_inv, E.map_inv, E.map_id]
    simp only [N.comp_assoc]
    rw [← N.comp_assoc (E.μInv x y) (E.μHom x y), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.braid (E.mapObj x) (E.mapObj y)) (N.braidInv (E.mapObj x) (E.mapObj y)),
        N.braid_comp_inv, N.id_comp, E.μ_hom_inv]
  braid_natural f g := by
    apply ff_injective E
    rw [E.map_comp, E.map_comp, E.map_inv, E.map_inv]
    rw [← N.comp_assoc (E.mapHom (M.tensorHom g f)) (E.μHom _ _), E.μ_natural g f,
        N.comp_assoc, N.comp_assoc,
        ← N.comp_assoc (N.tensorHom (E.mapHom g) (E.mapHom f)) (N.braid _ _),
        N.braid_natural, N.comp_assoc, ff_μInv_natural E f g, N.comp_assoc]
  hexagon₁ x y z := by
    apply ff_injective E
    rw [E.map_inv]
    simp only [E.map_comp]
    rw [ff_map_tensorHom_eq, ff_map_tensorHom_eq, E.map_inv, E.map_inv, E.map_id, E.map_id,
        ff_map_assocHom_eq E z x y, ff_map_assocInv_eq E x z y, ff_map_assocHom_eq E x y z]
    simp only [N.comp_assoc]
    -- Cancel adjacent `μInv ∘ μHom` pairs on RHS!
    rw [← N.comp_assoc (E.μInv (M.tensorObj z x) y) (E.μHom (M.tensorObj z x) y), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv (M.tensorObj x z) y) (E.μHom (M.tensorObj x z) y), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv x (M.tensorObj z y)) (E.μHom x (M.tensorObj z y)), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv x (M.tensorObj y z)) (E.μHom x (M.tensorObj y z)), E.μ_inv_hom, N.id_comp]
    -- Now cancel the inner `(μInv z x ⊗ id) ∘ ((μHom z x ∘ braid x z ∘ μInv x z) ⊗ id) ∘ (μHom x z ⊗ id)`
    rw [← N.comp_assoc (N.tensorHom (E.μInv z x) (N.id (E.mapObj y))),
        N.tensor_comp, N.id_comp,
        ← N.comp_assoc (E.μInv z x) (E.μHom z x), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.tensorHom (N.comp (N.braid (E.mapObj x) (E.mapObj z)) (E.μInv x z)) (N.id (E.mapObj y))),
        N.tensor_comp, N.id_comp, N.comp_assoc, E.μ_inv_hom, N.comp_id]
    -- And the inner `(id ⊗ μInv z y) ∘ (id ⊗ (μHom z y ∘ braid y z ∘ μInv y z)) ∘ (id ⊗ μHom y z)`
    rw [← N.comp_assoc (N.tensorHom (N.id (E.mapObj x)) (E.μInv z y)),
        N.tensor_comp, N.id_comp,
        ← N.comp_assoc (E.μInv z y) (E.μHom z y), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.tensorHom (N.id (E.mapObj x)) (N.comp (N.braid (E.mapObj y) (E.mapObj z)) (E.μInv y z))),
        N.tensor_comp, N.id_comp, N.comp_assoc, E.μ_inv_hom, N.comp_id]
    have hNat : N.comp (N.tensorHom (N.id (E.mapObj z)) (E.μHom x y))
        (N.comp (N.braid (N.tensorObj (E.mapObj x) (E.mapObj y)) (E.mapObj z))
          (N.tensorHom (E.μInv x y) (N.id (E.mapObj z)))) =
        N.braid (E.mapObj (M.tensorObj x y)) (E.mapObj z) := by
      rw [← N.comp_assoc, N.braid_natural (E.μHom x y) (N.id (E.mapObj z)),
          N.comp_assoc, N.tensor_comp, E.μ_hom_inv, N.id_comp, N.tensor_id, N.comp_id]
    rw [← hNat, N.hexagon₁ (E.mapObj x) (E.mapObj y) (E.mapObj z)]
    simp only [N.comp_assoc]
  hexagon₂ x y z := by
    apply ff_injective E
    rw [E.map_inv]
    simp only [E.map_comp]
    rw [ff_map_tensorHom_eq, ff_map_tensorHom_eq, E.map_inv, E.map_inv, E.map_id, E.map_id,
        ff_map_assocInv_eq E y z x, ff_map_assocHom_eq E y x z, ff_map_assocInv_eq E x y z]
    simp only [N.comp_assoc]
    rw [← N.comp_assoc (E.μInv y (M.tensorObj z x)) (E.μHom y (M.tensorObj z x)), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv y (M.tensorObj x z)) (E.μHom y (M.tensorObj x z)), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv (M.tensorObj y x) z) (E.μHom (M.tensorObj y x) z), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (E.μInv (M.tensorObj x y) z) (E.μHom (M.tensorObj x y) z), E.μ_inv_hom, N.id_comp]
    rw [← N.comp_assoc (N.tensorHom (N.id (E.mapObj y)) (E.μInv z x)),
        N.tensor_comp, N.id_comp,
        ← N.comp_assoc (E.μInv z x) (E.μHom z x), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.tensorHom (N.id (E.mapObj y)) (N.comp (N.braid (E.mapObj x) (E.mapObj z)) (E.μInv x z))),
        N.tensor_comp, N.id_comp, N.comp_assoc, E.μ_inv_hom, N.comp_id]
    rw [← N.comp_assoc (N.tensorHom (E.μInv y x) (N.id (E.mapObj z))),
        N.tensor_comp, N.id_comp,
        ← N.comp_assoc (E.μInv y x) (E.μHom y x), E.μ_inv_hom, N.id_comp,
        ← N.comp_assoc (N.tensorHom (N.comp (N.braid (E.mapObj x) (E.mapObj y)) (E.μInv x y)) (N.id (E.mapObj z))),
        N.tensor_comp, N.id_comp, N.comp_assoc, E.μ_inv_hom, N.comp_id]
    have hNat : N.comp (N.tensorHom (E.μHom y z) (N.id (E.mapObj x)))
        (N.comp (N.braid (E.mapObj x) (N.tensorObj (E.mapObj y) (E.mapObj z)))
          (N.tensorHom (N.id (E.mapObj x)) (E.μInv y z))) =
        N.braid (E.mapObj x) (E.mapObj (M.tensorObj y z)) := by
      rw [← N.comp_assoc, N.braid_natural (N.id (E.mapObj x)) (E.μHom y z),
          N.comp_assoc, N.tensor_comp, N.id_comp, E.μ_hom_inv, N.tensor_id, N.comp_id]
    rw [← hNat, N.hexagon₂ (E.mapObj x) (E.mapObj y) (E.mapObj z)]
    simp only [N.comp_assoc]

end PullbackBraiding

/-! ## Section 5: Part (b.2) — Braided Monoidal Emergence for Any Weak `GPSTricategory` via `TriDHTT.gpsCoherence` -/

section Strict2AdjConj

/-- In a `Strict2Cat`, conjugating `Φ : K.Hom2 f g` (on `i1 → i1`) by an internal
adjoint equivalence `l : i0 → i1`, `r : i1 → i0` with `ε : l • r ≅ id₁ i1`,
`η : id₁ i0 ≅ r • l` is a constructive bijection on 2-morphisms. -/
private def s2AdjConj {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    {f g : K.Hom i1 i1} (Φ : K.Hom2 f g) :
    K.Hom2 (K.comp₁ r (K.comp₁ f l)) (K.comp₁ r (K.comp₁ g l)) :=
  K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l))

private theorem s2_conj_eq_dom {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (f : K.Hom i1 i1) :
    K.comp₁ (K.comp₁ l (K.comp₁ r (K.comp₁ f l))) r =
      K.comp₁ (K.comp₁ l r) (K.comp₁ f (K.comp₁ l r)) := by
  rw [← K.assoc₁ l r (K.comp₁ f l), K.assoc₁ (K.comp₁ l r) (K.comp₁ f l) r, K.assoc₁ f l r]

private theorem s2_conj_eq_cod {K : Strict2Cat} {i1 : K.Obj}
    (f : K.Hom i1 i1) :
    K.comp₁ (K.id₁ i1) (K.comp₁ f (K.id₁ i1)) = f := by
  rw [K.comp₁_id, K.id_comp₁]

/-- Constructive inverse to `s2AdjConj l r` using `ε : l • r ≅ id₁ i1`. -/
private def s2AdjConjInv {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r))
    {f g : K.Hom i1 i1}
    (Ψ : K.Hom2 (K.comp₁ r (K.comp₁ f l)) (K.comp₁ r (K.comp₁ g l))) : K.Hom2 f g :=
  K.vcomp (K.eqToHom₂ (s2_conj_eq_cod g))
    (K.vcomp (K.hcomp ε (K.hcomp (K.id₂ g) ε))
      (K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r g))
        (K.vcomp (K.hcomp (K.hcomp (K.id₂ l) Ψ) (K.id₂ r))
          (K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r f).symm)
            (K.vcomp (K.hcomp εInv (K.hcomp (K.id₂ f) εInv))
              (K.eqToHom₂ (s2_conj_eq_cod f).symm))))))

private theorem s2_hcomp_eqToHom₂_assoc {K : Strict2Cat} {a b c d : K.Obj}
    {h₁ h₂ : K.Hom c d} {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b}
    (Θ : K.Hom2 h₁ h₂) (Ψ : K.Hom2 g₁ g₂) (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.assoc₁ h₂ g₂ f₂)) (K.hcomp (K.hcomp Θ Ψ) Φ) =
      K.vcomp (K.hcomp Θ (K.hcomp Ψ Φ)) (K.eqToHom₂ (K.assoc₁ h₁ g₁ f₁)) :=
  K.hcomp_assoc Θ Ψ Φ

/-- Helper: `s2AdjConjInv l r ε εInv (s2AdjConj l r Φ) = Φ`. -/
private theorem s2AdjConjInv_left {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r))
    (hε : K.vcomp ε εInv = K.id₂ (K.id₁ i1))
    {f g : K.Hom i1 i1} (Φ : K.Hom2 f g) :
    s2AdjConjInv l r ε εInv (s2AdjConj l r Φ) = Φ := by
  unfold s2AdjConjInv s2AdjConj
  -- Push `(K.hcomp (K.hcomp (K.id₂ l) (K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l)))) (K.id₂ r))` through `s2_conj_eq_dom`
  have hDom : K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r g))
      (K.hcomp (K.hcomp (K.id₂ l) (K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l)))) (K.id₂ r)) =
      K.vcomp (K.hcomp (K.id₂ (K.comp₁ l r)) (K.hcomp Φ (K.id₂ (K.comp₁ l r))))
        (K.eqToHom₂ (s2_conj_eq_dom l r f)) := by
    have h1 := K.hcomp_assoc (K.id₂ l) (K.id₂ r) (K.hcomp Φ (K.id₂ l))
    -- Invert `h1`
    have h1' : K.vcomp (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ g l)).symm)
        (K.hcomp (K.id₂ l) (K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l)))) =
        K.vcomp (K.hcomp (K.id₂ (K.comp₁ l r)) (K.hcomp Φ (K.id₂ l)))
          (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ f l)).symm) := by
      have ha := congrArg (fun z => K.vcomp (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ g l)).symm)
        (K.vcomp z (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ f l)).symm))) h1
      simp only [K.vcomp_assoc] at ha
      rw [← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ g l)).symm)
            (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ g l))),
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.vcomp_id, K.hcomp_id] at ha
      exact ha.symm
    have h2 := K.hcomp_assoc (K.id₂ (K.comp₁ l r)) (K.hcomp Φ (K.id₂ l)) (K.id₂ r)
    have h3 := K.hcomp_assoc Φ (K.id₂ l) (K.id₂ r)
    rw [K.hcomp_id l r] at h3
    have hSplitG : K.eqToHom₂ (s2_conj_eq_dom l r g) =
        K.vcomp (K.hcomp (K.id₂ (K.comp₁ l r)) (K.eqToHom₂ (K.assoc₁ g l r)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) (K.comp₁ g l) r))
            (K.hcomp (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ g l)).symm) (K.id₂ r))) := by
      have hi1 : K.id₂ (K.comp₁ l r) = K.eqToHom₂ (rfl : K.comp₁ l r = K.comp₁ l r) := rfl
      have hi2 : K.id₂ r = K.eqToHom₂ (rfl : r = r) := rfl
      rw [hi1, hi2, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
          s2_eqToHom₂_trans, s2_eqToHom₂_trans]
    have hSplitF : K.eqToHom₂ (s2_conj_eq_dom l r f) =
        K.vcomp (K.hcomp (K.id₂ (K.comp₁ l r)) (K.eqToHom₂ (K.assoc₁ f l r)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) (K.comp₁ f l) r))
            (K.hcomp (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ f l)).symm) (K.id₂ r))) := by
      have hi1 : K.id₂ (K.comp₁ l r) = K.eqToHom₂ (rfl : K.comp₁ l r = K.comp₁ l r) := rfl
      have hi2 : K.id₂ r = K.eqToHom₂ (rfl : r = r) := rfl
      rw [hi1, hi2, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
          s2_eqToHom₂_trans, s2_eqToHom₂_trans]
    rw [hSplitG, hSplitF]
    rw [K.vcomp_assoc, K.vcomp_assoc, K.interchange, K.id_vcomp, h1', s2_hcomp_idR_vcomp,
        ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) (K.comp₁ g l) r)), h2,
        K.vcomp_assoc, ← K.vcomp_assoc (K.hcomp (K.id₂ (K.comp₁ l r)) (K.eqToHom₂ (K.assoc₁ g l r))),
        K.interchange, K.id_vcomp, h3, s2_hcomp_idL_vcomp, K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ (s2_conj_eq_dom l r g)), hDom]
  rw [K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (s2_conj_eq_dom l r f)) (K.eqToHom₂ (s2_conj_eq_dom l r f).symm),
      s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp]
  rw [← K.vcomp_assoc (K.hcomp ε (K.hcomp (K.id₂ g) ε)), K.interchange, K.vcomp_id,
      K.interchange, K.id_vcomp, K.vcomp_id,
      ← K.vcomp_assoc (K.hcomp ε (K.hcomp Φ ε)),
      K.interchange, hε, K.interchange, K.vcomp_id, hε]
  have hCod : K.vcomp (K.eqToHom₂ (s2_conj_eq_cod g))
      (K.hcomp (K.id₂ (K.id₁ i1)) (K.hcomp Φ (K.id₂ (K.id₁ i1)))) =
      K.vcomp Φ (K.eqToHom₂ (s2_conj_eq_cod f)) := by
    have hSG : K.eqToHom₂ (s2_conj_eq_cod g) =
        K.vcomp (K.eqToHom₂ (K.id_comp₁ g))
          (K.hcomp (K.id₂ (K.id₁ i1)) (K.eqToHom₂ (K.comp₁_id g))) := by
      have hi : K.id₂ (K.id₁ i1) = K.eqToHom₂ (rfl : K.id₁ i1 = K.id₁ i1) := rfl
      rw [hi, K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans]
    have hSF : K.eqToHom₂ (s2_conj_eq_cod f) =
        K.vcomp (K.eqToHom₂ (K.id_comp₁ f))
          (K.hcomp (K.id₂ (K.id₁ i1)) (K.eqToHom₂ (K.comp₁_id f))) := by
      have hi : K.id₂ (K.id₁ i1) = K.eqToHom₂ (rfl : K.id₁ i1 = K.id₁ i1) := rfl
      rw [hi, K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans]
    rw [hSG, hSF, K.vcomp_assoc, K.interchange, K.id_vcomp, K.hcomp_id_right Φ,
        s2_hcomp_idL_vcomp, ← K.vcomp_assoc, K.id_hcomp Φ, K.vcomp_assoc]
  rw [← K.vcomp_assoc, hCod, K.vcomp_assoc, s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.vcomp_id]

/-- Injectivity of `s2AdjConjInv l r ε εInv` (when `l ⊣ r` is an equivalence in `K`, i.e.
`η : id₁ i0 ≅ r • l` also exists): since left-whiskering by `l` and right-whiskering by `r`
are both injective in `Bicategory.ofStrict2Cat K`, `s2AdjConjInv` is injective, hence
`s2AdjConj l r (s2AdjConjInv l r ε εInv Ψ) = Ψ`! -/
private theorem s2AdjConjInv_right {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (η : K.Hom2 (K.id₁ i0) (K.comp₁ r l)) (ηInv : K.Hom2 (K.comp₁ r l) (K.id₁ i0))
    (hη : K.vcomp ηInv η = K.id₂ (K.id₁ i0))
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r))
    (hε : K.vcomp ε εInv = K.id₂ (K.id₁ i1))
    (hεInv : K.vcomp εInv ε = K.id₂ (K.comp₁ l r))
    {f g : K.Hom i1 i1}
    (Ψ : K.Hom2 (K.comp₁ r (K.comp₁ f l)) (K.comp₁ r (K.comp₁ g l))) :
    s2AdjConj l r (s2AdjConjInv l r ε εInv Ψ) = Ψ := by
  let B := Bicategory.ofStrict2Cat K
  have hInjL : ∀ {u v : K.Hom i0 i0} {α β : K.Hom2 u v},
      K.hcomp (K.id₂ l) α = K.hcomp (K.id₂ l) β → α = β := by
    intro u v α β h
    have h1 := congrArg (fun z => B.vcomp (bicatAdjLeftLInv B l r ηInv v)
      (B.vcomp (B.hcomp (B.id₂ r) z) (bicatAdjLeftL B l r η u))) h
    have hL : ∀ (γ : B.Hom2 u v),
        B.vcomp (bicatAdjLeftLInv B l r ηInv v)
          (B.vcomp (B.hcomp (B.id₂ r) (B.hcomp (B.id₂ l) γ)) (bicatAdjLeftL B l r η u)) = γ := by
      intro γ
      rw [bicatAdjLeft_natural B l r η γ, ← B.vcomp_assoc,
          bicatAdjLeft_inv_hom B l r η ηInv hη v, B.id_vcomp]
    exact (hL α).symm.trans (h1.trans (hL β))
  have hInjR : ∀ {u v : K.Hom i0 i1} {α β : K.Hom2 u v},
      K.hcomp α (K.id₂ r) = K.hcomp β (K.id₂ r) → α = β := by
    intro u v α β h
    exact bicatAdjRight_whiskerR_injective B r l ηInv η hη h
  have hInjInv : ∀ {Ψ₁ Ψ₂ : K.Hom2 (K.comp₁ r (K.comp₁ f l)) (K.comp₁ r (K.comp₁ g l))},
      s2AdjConjInv l r ε εInv Ψ₁ = s2AdjConjInv l r ε εInv Ψ₂ → Ψ₁ = Ψ₂ := by
    intro Ψ₁ Ψ₂ h
    unfold s2AdjConjInv at h
    have cancel : ∀ (Θ : K.Hom2 (K.comp₁ r (K.comp₁ f l)) (K.comp₁ r (K.comp₁ g l))),
        K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r g).symm)
          (K.vcomp (K.hcomp εInv (K.hcomp (K.id₂ g) εInv))
            (K.vcomp (K.eqToHom₂ (s2_conj_eq_cod g).symm)
              (K.vcomp
                (K.vcomp (K.eqToHom₂ (s2_conj_eq_cod g))
                  (K.vcomp (K.hcomp ε (K.hcomp (K.id₂ g) ε))
                    (K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r g))
                      (K.vcomp (K.hcomp (K.hcomp (K.id₂ l) Θ) (K.id₂ r))
                        (K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r f).symm)
                          (K.vcomp (K.hcomp εInv (K.hcomp (K.id₂ f) εInv))
                            (K.eqToHom₂ (s2_conj_eq_cod f).symm)))))))
                (K.vcomp (K.eqToHom₂ (s2_conj_eq_cod f))
                  (K.vcomp (K.hcomp ε (K.hcomp (K.id₂ f) ε))
                    (K.eqToHom₂ (s2_conj_eq_dom l r f))))))) =
        K.hcomp (K.hcomp (K.id₂ l) Θ) (K.id₂ r) := by
      intro Θ
      simp only [K.vcomp_assoc]
      rw [← K.vcomp_assoc (K.eqToHom₂ (s2_conj_eq_cod g).symm) (K.eqToHom₂ (s2_conj_eq_cod g)),
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
          ← K.vcomp_assoc (K.hcomp εInv (K.hcomp (K.id₂ g) εInv)) (K.hcomp ε (K.hcomp (K.id₂ g) ε)),
          K.interchange, hεInv, K.interchange, K.id_vcomp, hεInv, K.hcomp_id, K.hcomp_id, K.id_vcomp,
          ← K.vcomp_assoc (K.eqToHom₂ (s2_conj_eq_dom l r g).symm) (K.eqToHom₂ (s2_conj_eq_dom l r g)),
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
          ← K.vcomp_assoc (K.eqToHom₂ (s2_conj_eq_cod f).symm) (K.eqToHom₂ (s2_conj_eq_cod f)),
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
          ← K.vcomp_assoc (K.hcomp εInv (K.hcomp (K.id₂ f) εInv)) (K.hcomp ε (K.hcomp (K.id₂ f) ε)),
          K.interchange, hεInv, K.interchange, K.id_vcomp, hεInv, K.hcomp_id, K.hcomp_id, K.id_vcomp,
          s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.vcomp_id]
    have h2 : K.hcomp (K.hcomp (K.id₂ l) Ψ₁) (K.id₂ r) =
        K.hcomp (K.hcomp (K.id₂ l) Ψ₂) (K.id₂ r) :=
      (cancel Ψ₁).symm.trans ((congrArg (fun z =>
        K.vcomp (K.eqToHom₂ (s2_conj_eq_dom l r g).symm)
          (K.vcomp (K.hcomp εInv (K.hcomp (K.id₂ g) εInv))
            (K.vcomp (K.eqToHom₂ (s2_conj_eq_cod g).symm)
              (K.vcomp z
                (K.vcomp (K.eqToHom₂ (s2_conj_eq_cod f))
                  (K.vcomp (K.hcomp ε (K.hcomp (K.id₂ f) ε))
                    (K.eqToHom₂ (s2_conj_eq_dom l r f)))))))) h).trans (cancel Ψ₂))
    exact hInjL (hInjR h2)
  exact hInjInv (s2AdjConjInv_left l r ε εInv hε (s2AdjConjInv l r ε εInv Ψ))

/-! ### Strong Monoidal Multiplication for Conjugated Endomorphisms in `Strict2Cat` -/

private theorem s2_adjMul_eq1 {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (g f : K.Hom i1 i1) :
    K.comp₁ (K.comp₁ r (K.comp₁ g l)) (K.comp₁ r (K.comp₁ f l)) =
      K.comp₁ r (K.comp₁ (K.comp₁ g (K.comp₁ (K.comp₁ l r) f)) l) := by
  simp only [K.assoc₁]

private theorem s2_adjMul_eq2 {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (g f : K.Hom i1 i1) :
    K.comp₁ r (K.comp₁ (K.comp₁ g (K.comp₁ (K.id₁ i1) f)) l) =
      K.comp₁ r (K.comp₁ (K.comp₁ g f) l) := by
  rw [K.id_comp₁]

private def s2AdjMulHom {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (g f : K.Hom i1 i1) :
    K.Hom2
      (K.comp₁ (K.comp₁ r (K.comp₁ g l)) (K.comp₁ r (K.comp₁ f l)))
      (K.comp₁ r (K.comp₁ (K.comp₁ g f) l)) :=
  K.vcomp (K.eqToHom₂ (s2_adjMul_eq2 l r g f))
    (K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g) (K.hcomp ε (K.id₂ f))) (K.id₂ l)))
      (K.eqToHom₂ (s2_adjMul_eq1 l r g f)))

private def s2AdjMulInv {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r)) (g f : K.Hom i1 i1) :
    K.Hom2
      (K.comp₁ r (K.comp₁ (K.comp₁ g f) l))
      (K.comp₁ (K.comp₁ r (K.comp₁ g l)) (K.comp₁ r (K.comp₁ f l))) :=
  K.vcomp (K.eqToHom₂ (s2_adjMul_eq1 l r g f).symm)
    (K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g) (K.hcomp εInv (K.id₂ f))) (K.id₂ l)))
      (K.eqToHom₂ (s2_adjMul_eq2 l r g f).symm))

private theorem s2AdjMul_inv_hom {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r))
    (hεInv : K.vcomp εInv ε = K.id₂ (K.comp₁ l r)) (g f : K.Hom i1 i1) :
    K.vcomp (s2AdjMulInv l r εInv g f) (s2AdjMulHom l r ε g f) = K.id₂ _ := by
  unfold s2AdjMulInv s2AdjMulHom
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ (s2_adjMul_eq2 l r g f).symm) (K.eqToHom₂ (s2_adjMul_eq2 l r g f)),
      s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
      ← K.vcomp_assoc (K.hcomp (K.id₂ r) _),
      K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
      K.interchange, K.id_vcomp, K.interchange, hεInv, K.id_vcomp,
      K.hcomp_id, K.hcomp_id, K.hcomp_id, K.hcomp_id, K.id_vcomp,
      s2_eqToHom₂_trans, s2_eqToHom₂_refl]

private theorem s2AdjMul_hom_inv {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1)) (εInv : K.Hom2 (K.id₁ i1) (K.comp₁ l r))
    (hε : K.vcomp ε εInv = K.id₂ (K.id₁ i1)) (g f : K.Hom i1 i1) :
    K.vcomp (s2AdjMulHom l r ε g f) (s2AdjMulInv l r εInv g f) = K.id₂ _ := by
  unfold s2AdjMulInv s2AdjMulHom
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ (s2_adjMul_eq1 l r g f)) (K.eqToHom₂ (s2_adjMul_eq1 l r g f).symm),
      s2_eqToHom₂_trans, s2_eqToHom₂_refl, K.id_vcomp,
      ← K.vcomp_assoc (K.hcomp (K.id₂ r) _),
      K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
      K.interchange, K.id_vcomp, K.interchange, hε, K.id_vcomp,
      K.hcomp_id, K.hcomp_id, K.hcomp_id, K.hcomp_id, K.id_vcomp,
      s2_eqToHom₂_trans, s2_eqToHom₂_refl]

private theorem s2_eqToHom₂_hcomp_nat2 {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    {g₁ g₂ f₁ f₂ : K.Hom i1 i1} (Ψ : K.Hom2 g₁ g₂) (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (K.eqToHom₂ (s2_adjMul_eq1 l r g₂ f₂))
      (K.hcomp (s2AdjConj l r Ψ) (s2AdjConj l r Φ)) =
    K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp Ψ (K.hcomp (K.id₂ (K.comp₁ l r)) Φ)) (K.id₂ l)))
      (K.eqToHom₂ (s2_adjMul_eq1 l r g₁ f₁)) := by
  let B := Bicategory.ofStrict2Cat K
  have h1 : ∀ {g f : K.Hom i1 i1},
      K.eqToHom₂ (s2_adjMul_eq1 l r g f) =
      K.vcomp (K.hcomp (K.id₂ r) (K.eqToHom₂ (K.assoc₁ g (K.comp₁ (K.comp₁ l r) f) l).symm))
        (K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) f l).symm)))
          (K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ f l)).symm)))
            (K.vcomp (K.hcomp (K.id₂ r) (K.eqToHom₂ (K.assoc₁ g l (K.comp₁ r (K.comp₁ f l)))))
              (K.eqToHom₂ (K.assoc₁ r (K.comp₁ g l) (K.comp₁ r (K.comp₁ f l))))))) := by
    intro g f
    have hi : ∀ {a b : K.Obj} (u : K.Hom a b), K.id₂ u = K.eqToHom₂ (rfl : u = u) := fun _ => rfl
    rw [hi r, hi g, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        s2_eqToHom₂_trans, s2_eqToHom₂_trans, s2_eqToHom₂_trans, s2_eqToHom₂_trans]
  rw [h1, h1]
  unfold s2AdjConj
  simp only [K.vcomp_assoc]
  rw [K.hcomp_assoc (K.id₂ r) (K.hcomp Ψ (K.id₂ l)) (K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l)))]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ r) (K.eqToHom₂ (K.assoc₁ g₂ l (K.comp₁ r (K.comp₁ f₂ l))))),
      K.interchange, K.id_vcomp, K.hcomp_assoc Ψ (K.id₂ l) (K.hcomp (K.id₂ r) (K.hcomp Φ (K.id₂ l))),
      s2_hcomp_idL_vcomp]
  simp only [K.vcomp_assoc]
  have hInvAssoc : ∀ {a b c d : K.Obj} {h₁ h₂ : K.Hom c d} {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b}
      (Θ : K.Hom2 h₁ h₂) (Ψ' : K.Hom2 g₁ g₂) (Φ' : K.Hom2 f₁ f₂),
      K.vcomp (K.eqToHom₂ (K.assoc₁ h₂ g₂ f₂).symm) (K.hcomp Θ (K.hcomp Ψ' Φ')) =
        K.vcomp (K.hcomp (K.hcomp Θ Ψ') Φ') (K.eqToHom₂ (K.assoc₁ h₁ g₁ f₁).symm) := fun Θ Ψ' Φ' =>
    (B.assocInv_natural Θ Ψ' Φ').symm
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ r) (K.hcomp (K.id₂ g₂) (K.eqToHom₂ (K.assoc₁ l r (K.comp₁ f₂ l)).symm))),
      K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
      hInvAssoc (K.id₂ l) (K.id₂ r) (K.hcomp Φ (K.id₂ l)), K.hcomp_id l r,
      ← K.vcomp_id Ψ, ← K.interchange, s2_hcomp_idL_vcomp]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ r) (K.hcomp (K.id₂ g₂) (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) f₂ l).symm))),
      K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
      hInvAssoc (K.id₂ (K.comp₁ l r)) Φ (K.id₂ l),
      ← K.vcomp_id Ψ, ← K.interchange, s2_hcomp_idL_vcomp]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ r) (K.eqToHom₂ (K.assoc₁ g₂ (K.comp₁ (K.comp₁ l r) f₂) l).symm)),
      K.interchange, K.id_vcomp,
      hInvAssoc Ψ (K.hcomp (K.id₂ (K.comp₁ l r)) Φ) (K.id₂ l),
      s2_hcomp_idL_vcomp]
  simp only [K.vcomp_assoc, K.vcomp_id]

private theorem s2AdjMul_natural {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1))
    {g₁ g₂ f₁ f₂ : K.Hom i1 i1} (Ψ : K.Hom2 g₁ g₂) (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (s2AdjConj l r (K.hcomp Ψ Φ)) (s2AdjMulHom l r ε g₁ f₁) =
      K.vcomp (s2AdjMulHom l r ε g₂ f₂) (K.hcomp (s2AdjConj l r Ψ) (s2AdjConj l r Φ)) := by
  unfold s2AdjMulHom
  simp only [K.vcomp_assoc]
  rw [s2_eqToHom₂_hcomp_nat2 l r Ψ Φ]
  have hMid : K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g₂) (K.hcomp ε (K.id₂ f₂))) (K.id₂ l)))
      (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp Ψ (K.hcomp (K.id₂ (K.comp₁ l r)) Φ)) (K.id₂ l))) =
      K.vcomp (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp Ψ (K.hcomp (K.id₂ (K.id₁ i1)) Φ)) (K.id₂ l)))
        (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g₁) (K.hcomp ε (K.id₂ f₁))) (K.id₂ l))) := by
    rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
        K.interchange, K.vcomp_id, K.id_vcomp,
        K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.interchange, K.vcomp_id,
        K.interchange, K.id_vcomp, K.vcomp_id]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g₂) (K.hcomp ε (K.id₂ f₂))) (K.id₂ l))),
      hMid]
  have h2 : K.vcomp (s2AdjConj l r (K.hcomp Ψ Φ)) (K.eqToHom₂ (s2_adjMul_eq2 l r g₁ f₁)) =
      K.vcomp (K.eqToHom₂ (s2_adjMul_eq2 l r g₂ f₂))
        (K.hcomp (K.id₂ r) (K.hcomp (K.hcomp Ψ (K.hcomp (K.id₂ (K.id₁ i1)) Φ)) (K.id₂ l))) := by
    have hS : ∀ {g f : K.Hom i1 i1}, K.eqToHom₂ (s2_adjMul_eq2 l r g f) =
        K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.id_comp₁ f))) (K.id₂ l)) := by
      intro g f
      have hi : ∀ {a b : K.Obj} (u : K.Hom a b), K.id₂ u = K.eqToHom₂ (rfl : u = u) := fun _ => rfl
      rw [hi r, hi g, hi l, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
          K.toStrict2CatCore.hcomp_eqToHom₂]
    rw [hS, hS]
    unfold s2AdjConj
    rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.interchange, K.vcomp_id,
        K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.id_hcomp Φ]
  rw [← K.vcomp_assoc (s2AdjConj l r (K.hcomp Ψ Φ)), h2]
  simp only [K.vcomp_assoc]

private def s2AdjCollapse {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1))
    (g f : K.Hom i1 i1) :
    K.Hom2 (K.comp₁ g (K.comp₁ (K.comp₁ l r) f)) (K.comp₁ g f) :=
  K.vcomp (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.id_comp₁ f)))
    (K.hcomp (K.id₂ g) (K.hcomp ε (K.id₂ f)))

private theorem s2AdjMulHom_eq_collapse {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1))
    (g f : K.Hom i1 i1) :
    s2AdjMulHom l r ε g f =
      K.vcomp (s2AdjConj l r (s2AdjCollapse l r ε g f))
        (K.eqToHom₂ (s2_adjMul_eq1 l r g f)) := by
  unfold s2AdjMulHom s2AdjConj s2AdjCollapse
  have hS : K.eqToHom₂ (s2_adjMul_eq2 l r g f) =
      K.hcomp (K.id₂ r) (K.hcomp (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.id_comp₁ f))) (K.id₂ l)) := by
    have hi : ∀ {a b : K.Obj} (u : K.Hom a b), K.id₂ u = K.eqToHom₂ (rfl : u = u) := fun _ => rfl
    rw [hi r, hi g, hi l, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.hcomp_eqToHom₂]
  rw [hS, ← K.vcomp_assoc, K.interchange, K.id_vcomp, K.interchange, K.id_vcomp]

private theorem s2AdjConj_vcomp {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0)
    {f g h : K.Hom i1 i1} (Ψ : K.Hom2 g h) (Φ : K.Hom2 f g) :
    s2AdjConj l r (K.vcomp Ψ Φ) = K.vcomp (s2AdjConj l r Ψ) (s2AdjConj l r Φ) := by
  unfold s2AdjConj
  rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp]

private theorem s2AdjConj_id {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (f : K.Hom i1 i1) :
    s2AdjConj l r (K.id₂ f) = K.id₂ (K.comp₁ r (K.comp₁ f l)) := by
  unfold s2AdjConj
  rw [K.hcomp_id, K.hcomp_id]

private theorem s2AdjMul_assoc {K : Strict2Cat} {i0 i1 : K.Obj}
    (l : K.Hom i0 i1) (r : K.Hom i1 i0) (ε : K.Hom2 (K.comp₁ l r) (K.id₁ i1))
    (h g f : K.Hom i1 i1) :
    K.vcomp (s2AdjConj l r (K.eqToHom₂ (K.assoc₁ h g f)))
      (K.vcomp (s2AdjMulHom l r ε (K.comp₁ h g) f)
        (K.hcomp (s2AdjMulHom l r ε h g) (K.id₂ (K.comp₁ r (K.comp₁ f l))))) =
    K.vcomp (s2AdjMulHom l r ε h (K.comp₁ g f))
      (K.vcomp (K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ h l))) (s2AdjMulHom l r ε g f))
        (K.eqToHom₂ (K.assoc₁ (K.comp₁ r (K.comp₁ h l)) (K.comp₁ r (K.comp₁ g l)) (K.comp₁ r (K.comp₁ f l))))) := by
  rw [s2AdjMulHom_eq_collapse l r ε h g, s2AdjMulHom_eq_collapse l r ε g f]
  have hL1 : K.hcomp (K.vcomp (s2AdjConj l r (s2AdjCollapse l r ε h g)) (K.eqToHom₂ (s2_adjMul_eq1 l r h g)))
      (K.id₂ (K.comp₁ r (K.comp₁ f l))) =
      K.vcomp (K.hcomp (s2AdjConj l r (s2AdjCollapse l r ε h g)) (s2AdjConj l r (K.id₂ f)))
        (K.hcomp (K.eqToHom₂ (s2_adjMul_eq1 l r h g)) (K.id₂ (K.comp₁ r (K.comp₁ f l)))) := by
    rw [s2AdjConj_id, K.interchange, K.id_vcomp]
  have hR1 : K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ h l)))
      (K.vcomp (s2AdjConj l r (s2AdjCollapse l r ε g f)) (K.eqToHom₂ (s2_adjMul_eq1 l r g f))) =
      K.vcomp (K.hcomp (s2AdjConj l r (K.id₂ h)) (s2AdjConj l r (s2AdjCollapse l r ε g f)))
        (K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ h l))) (K.eqToHom₂ (s2_adjMul_eq1 l r g f))) := by
    rw [s2AdjConj_id, K.interchange, K.id_vcomp]
  rw [hL1, hR1]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (s2AdjMulHom l r ε (K.comp₁ h g) f),
      ← s2AdjMul_natural l r ε (s2AdjCollapse l r ε h g) (K.id₂ f),
      ← K.vcomp_assoc (s2AdjMulHom l r ε h (K.comp₁ g f)),
      ← s2AdjMul_natural l r ε (K.id₂ h) (s2AdjCollapse l r ε g f)]
  rw [s2AdjMulHom_eq_collapse l r ε (K.comp₁ h (K.comp₁ (K.comp₁ l r) g)) f,
      s2AdjMulHom_eq_collapse l r ε h (K.comp₁ g (K.comp₁ (K.comp₁ l r) f))]
  simp only [K.vcomp_assoc]
  have hTailL : K.vcomp (K.eqToHom₂ (s2_adjMul_eq1 l r (K.comp₁ h (K.comp₁ (K.comp₁ l r) g)) f))
      (K.hcomp (K.eqToHom₂ (s2_adjMul_eq1 l r h g)) (K.id₂ (K.comp₁ r (K.comp₁ f l)))) =
      K.eqToHom₂ (by simp only [K.assoc₁]) := by
    have hi : K.id₂ (K.comp₁ r (K.comp₁ f l)) = K.eqToHom₂ (rfl : K.comp₁ r (K.comp₁ f l) = K.comp₁ r (K.comp₁ f l)) := rfl
    rw [hi, K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans]
  have hTailR : K.vcomp (K.eqToHom₂ (s2_adjMul_eq1 l r h (K.comp₁ g (K.comp₁ (K.comp₁ l r) f))))
      (K.vcomp (K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ h l))) (K.eqToHom₂ (s2_adjMul_eq1 l r g f)))
        (K.eqToHom₂ (K.assoc₁ (K.comp₁ r (K.comp₁ h l)) (K.comp₁ r (K.comp₁ g l)) (K.comp₁ r (K.comp₁ f l))))) =
      K.vcomp (s2AdjConj l r (K.eqToHom₂ (by simp only [K.assoc₁] :
          K.comp₁ (K.comp₁ h (K.comp₁ (K.comp₁ l r) g)) (K.comp₁ (K.comp₁ l r) f) =
            K.comp₁ h (K.comp₁ (K.comp₁ l r) (K.comp₁ g (K.comp₁ (K.comp₁ l r) f))))))
        (K.eqToHom₂ (by simp only [K.assoc₁])) := by
    have hi1 : K.id₂ (K.comp₁ r (K.comp₁ h l)) = K.eqToHom₂ (rfl : K.comp₁ r (K.comp₁ h l) = K.comp₁ r (K.comp₁ h l)) := rfl
    have hi2 : K.id₂ r = K.eqToHom₂ (rfl : r = r) := rfl
    have hi3 : K.id₂ l = K.eqToHom₂ (rfl : l = l) := rfl
    unfold s2AdjConj
    rw [hi1, hi2, hi3, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans, s2_eqToHom₂_trans, s2_eqToHom₂_trans]
  rw [hTailL, hTailR]
  simp only [← K.vcomp_assoc]
  rw [← s2AdjConj_vcomp, ← s2AdjConj_vcomp, ← s2AdjConj_vcomp, ← s2AdjConj_vcomp]
  apply congrArg (fun z => K.vcomp (s2AdjConj l r z) _)
  unfold s2AdjCollapse
  have hAssocMid :
      K.comp₁ (K.comp₁ h (K.comp₁ (K.comp₁ l r) g)) (K.comp₁ (K.comp₁ l r) f) =
        K.comp₁ h (K.comp₁ (K.comp₁ l r) (K.comp₁ g (K.comp₁ (K.comp₁ l r) f))) := by
    simp only [K.assoc₁]
  have hA := K.hcomp_assoc (K.id₂ h)
    (K.vcomp (K.eqToHom₂ (K.id_comp₁ g)) (K.hcomp ε (K.id₂ g)))
    (K.vcomp (K.eqToHom₂ (K.id_comp₁ f)) (K.hcomp ε (K.id₂ f)))
  have hSplit : K.eqToHom₂ hAssocMid =
      K.vcomp (K.hcomp (K.id₂ h) (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) g (K.comp₁ (K.comp₁ l r) f))))
        (K.eqToHom₂ (K.assoc₁ h (K.comp₁ (K.comp₁ l r) g) (K.comp₁ (K.comp₁ l r) f))) := by
    have hi : K.id₂ h = K.eqToHom₂ (rfl : h = h) := rfl
    rw [hi, K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans]
  rw [hSplit]
  rw [K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ h g f))]
  rw [K.interchange, K.id_vcomp, K.interchange, K.vcomp_id, K.interchange, K.vcomp_id, K.id_vcomp,
      hA]
  have hRHS_id : K.vcomp (K.hcomp (K.id₂ h) (K.vcomp (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.id_comp₁ f)))
        (K.hcomp (K.id₂ g) (K.hcomp ε (K.id₂ f)))))
      (K.vcomp (K.hcomp (K.id₂ h) (K.eqToHom₂ (K.id_comp₁ (K.comp₁ g (K.comp₁ (K.comp₁ l r) f)))))
        (K.vcomp (K.hcomp (K.id₂ h) (K.hcomp ε (K.id₂ (K.comp₁ g (K.comp₁ (K.comp₁ l r) f)))))
          (K.hcomp (K.id₂ h) (K.eqToHom₂ (K.assoc₁ (K.comp₁ l r) g (K.comp₁ (K.comp₁ l r) f)))))) =
      K.hcomp (K.id₂ h)
        (K.hcomp (K.vcomp (K.eqToHom₂ (K.id_comp₁ g)) (K.hcomp ε (K.id₂ g)))
          (K.vcomp (K.eqToHom₂ (K.id_comp₁ f)) (K.hcomp ε (K.id₂ f)))) := by
    rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.interchange, K.id_vcomp,
        K.interchange, K.id_vcomp]
    apply congrArg (K.hcomp (K.id₂ h))
    have h1 := K.id_hcomp (K.hcomp (K.id₂ g) (K.vcomp (K.eqToHom₂ (K.id_comp₁ f)) (K.hcomp ε (K.id₂ f))))
    rw [← K.vcomp_assoc (K.hcomp (K.id₂ g) (K.vcomp (K.eqToHom₂ (K.id_comp₁ f)) (K.hcomp ε (K.id₂ f)))),
        ← h1, K.vcomp_assoc,
        ← K.vcomp_assoc (K.hcomp (K.id₂ (K.id₁ i1)) _),
        K.interchange, K.id_vcomp, K.vcomp_id]
    have h2 := K.hcomp_assoc ε (K.id₂ g) (K.vcomp (K.eqToHom₂ (K.id_comp₁ f)) (K.hcomp ε (K.id₂ f)))
    have h3 : K.vcomp (K.eqToHom₂ (K.id_comp₁ (K.comp₁ g f))) (K.eqToHom₂ (K.assoc₁ (K.id₁ i1) g f)) =
        K.hcomp (K.eqToHom₂ (K.id_comp₁ g)) (K.id₂ f) := by
      have hi : K.id₂ f = K.eqToHom₂ (rfl : f = f) := rfl
      rw [hi, K.toStrict2CatCore.hcomp_eqToHom₂, s2_eqToHom₂_trans]
    rw [← h2, ← K.vcomp_assoc, h3, K.interchange, K.id_vcomp]
  rw [← hRHS_id]
  simp only [K.vcomp_assoc]

end Strict2AdjConj

/-! ### Instantiation on Any Weak `GPSTricategory` via `TriDHTT.gpsCoherence` -/

section GPSLoop2

/-- The endomorphism weak monoidal category `Ω²(T, pt)` of `T.id₁ pt` inside `T.hom pt pt`. -/
abbrev gpsLoop2Monoidal (T : GPSTricategory) (pt : T.Obj) : MonoidalCat where
  Obj := T.Hom₂ (T.id₁ pt) (T.id₁ pt)
  Hom α β := T.Hom₃ α β
  id α := (T.hom pt pt).id₂ α
  comp Ψ Φ := (T.hom pt pt).vcomp Ψ Φ
  id_comp Φ := (T.hom pt pt).id_vcomp Φ
  comp_id Φ := (T.hom pt pt).vcomp_id Φ
  comp_assoc Θ Ψ Φ := (T.hom pt pt).vcomp_assoc Θ Ψ Φ
  tensorObj β α := (T.hom pt pt).comp₁ β α
  tensorUnit := (T.hom pt pt).id₁ (T.id₁ pt)
  tensorHom Ψ Φ := (T.hom pt pt).hcomp Ψ Φ
  tensor_id β α := (T.hom pt pt).hcomp_id β α
  tensor_comp Ψ₂ Ψ₁ Φ₂ Φ₁ := (T.hom pt pt).interchange Ψ₂ Ψ₁ Φ₂ Φ₁
  assocHom γ β α := (T.hom pt pt).assocHom γ β α
  assocInv γ β α := (T.hom pt pt).assocInv γ β α
  assoc_inv_hom γ β α := (T.hom pt pt).assoc_inv_hom γ β α
  assoc_hom_inv γ β α := (T.hom pt pt).assoc_hom_inv γ β α
  assoc_natural Θ Ψ Φ := (T.hom pt pt).assoc_natural Θ Ψ Φ
  leftUnitorHom α := (T.hom pt pt).leftUnitorHom α
  leftUnitorInv α := (T.hom pt pt).leftUnitorInv α
  leftUnitor_inv_hom α := (T.hom pt pt).leftUnitor_inv_hom α
  leftUnitor_hom_inv α := (T.hom pt pt).leftUnitor_hom_inv α
  leftUnitor_natural Φ := (T.hom pt pt).leftUnitor_natural Φ
  rightUnitorHom β := (T.hom pt pt).rightUnitorHom β
  rightUnitorInv β := (T.hom pt pt).rightUnitorInv β
  rightUnitor_inv_hom β := (T.hom pt pt).rightUnitor_inv_hom β
  rightUnitor_hom_inv β := (T.hom pt pt).rightUnitor_hom_inv β
  rightUnitor_natural Ψ := (T.hom pt pt).rightUnitor_natural Ψ
  pentagon δ γ β α := (T.hom pt pt).pentagon δ γ β α
  triangle β α := (T.hom pt pt).triangle β α

/-- Strictified double loop braided monoidal category `Ω²(st T, pt)` whose braiding
is the Gray interchanger `(st T).inter`. -/
def gpsStrictifiedLoop2Braided (T : GPSTricategory) (pt : T.Obj) : StrictBraidedMonoidalCat :=
  grayLoop2Braided (st T) pt

private def biequivInvOfEq {B C : Bicategory} (e : Biequivalence B C) (P : Pseudofunctor B C)
    (h : e.toFun = P) {a b : B.Obj} {f g : B.Hom a b}
    (Ψ : C.Hom2 (P.mapHom f) (P.mapHom g)) : B.Hom2 f g := by
  subst h
  exact biequivHom2Inv e Ψ

private theorem biequivInvOfEq_left {B C : Bicategory} (e : Biequivalence B C) (P : Pseudofunctor B C)
    (h : e.toFun = P) {a b : B.Obj} {f g : B.Hom a b} (Φ : B.Hom2 f g) :
    biequivInvOfEq e P h (P.mapHom2 Φ) = Φ := by
  subst h
  exact biequivHom2Inv_map e Φ

private theorem biequivInvOfEq_right {B C : Bicategory} (e : Biequivalence B C) (P : Pseudofunctor B C)
    (h : e.toFun = P) {a b : B.Obj} {f g : B.Hom a b}
    (Ψ : C.Hom2 (P.mapHom f) (P.mapHom g)) :
    P.mapHom2 (biequivInvOfEq e P h Ψ) = Ψ := by
  subst h
  exact biequiv_map_hom2Inv e Ψ

/-- Polymorphic constructive fully faithful strong monoidal functor
`Ω²(T, pt) → Ω²(G, coh.toFun.mapObj pt)` induced by ANY `Triequivalence T G.toGPSTricategory`.
Keeping `G` and `coh` polymorphic avoids unfolding `st T` or `gpsCoherence T` inside `isDefEq`. -/
def triequivLoop2Functor {T : GPSTricategory} {G : GrayCategory}
    (coh : Triequivalence T G.toGPSTricategory) (pt : T.Obj) :
    FFStrongMonoidalToStrict (gpsLoop2Monoidal T pt) (grayLoop2Braided G (coh.toFun.mapObj pt)) :=
  let F := coh.toFun
  let K := G.hom (F.mapObj pt) (F.mapObj pt)
  let ι := F.ι pt
  let l : K.Hom (G.id₁ (F.mapObj pt)) (F.F₁ (T.id₁ pt)) := ι.toFun.app ()
  let r : K.Hom (F.F₁ (T.id₁ pt)) (G.id₁ (F.mapObj pt)) := ι.invFun.app ()
  let η : K.Hom2 (K.id₁ (G.id₁ (F.mapObj pt))) (K.comp₁ r l) := ι.unit.hom.app ()
  let ηInv : K.Hom2 (K.comp₁ r l) (K.id₁ (G.id₁ (F.mapObj pt))) := ι.unit.inv.app ()
  let ε : K.Hom2 (K.comp₁ l r) (K.id₁ (F.F₁ (T.id₁ pt))) := ι.counit.hom.app ()
  let εInv : K.Hom2 (K.id₁ (F.F₁ (T.id₁ pt))) (K.comp₁ l r) := ι.counit.inv.app ()
  {
    mapObj := fun α => K.comp₁ r (K.comp₁ (F.F₂ α) l)
    mapHom := fun Φ => s2AdjConj l r (F.F₃ Φ)
    invHom := fun Ψ => biequivInvOfEq (coh.localBiequiv pt pt) F.mapHom (coh.localBiequiv_eq pt pt)
      (s2AdjConjInv l r ε εInv Ψ)
    inv_map := fun Φ => by
      dsimp only
      rw [s2AdjConjInv_left l r ε εInv (ι.counit.hom_inv ()) (F.F₃ Φ)]
      exact biequivInvOfEq_left (coh.localBiequiv pt pt) F.mapHom (coh.localBiequiv_eq pt pt) Φ
    map_inv := fun Ψ => by
      dsimp only [TrihomomorphismData.F₃]
      rw [biequivInvOfEq_right (coh.localBiequiv pt pt) F.mapHom (coh.localBiequiv_eq pt pt)
            (s2AdjConjInv l r ε εInv Ψ)]
      exact s2AdjConjInv_right l r η ηInv (ι.unit.inv_hom ()) ε εInv
        (ι.counit.hom_inv ()) (ι.counit.inv_hom ()) Ψ
    map_id := fun α => by
      dsimp only [gpsLoop2Monoidal, grayLoop2Braided, TrihomomorphismData.F₃]
      rw [F.mapHom.map_id₂ α, s2AdjConj_id]
    map_comp := fun Ψ Φ => by
      dsimp only [gpsLoop2Monoidal, grayLoop2Braided, TrihomomorphismData.F₃]
      rw [F.mapHom.map_vcomp Ψ Φ, s2AdjConj_vcomp]
    μHom := fun β α =>
      K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom β α)) (s2AdjMulHom l r ε (F.F₂ β) (F.F₂ α))
    μInv := fun β α =>
      K.vcomp (s2AdjMulInv l r εInv (F.F₂ β) (F.F₂ α)) (s2AdjConj l r (F.mapHom.mapCompInv β α))
    μ_inv_hom := fun β α => by
      dsimp only [gpsLoop2Monoidal, grayLoop2Braided]
      have hInv : K.vcomp (F.mapHom.mapCompInv β α) (F.mapHom.mapCompHom β α) = K.id₂ _ :=
        F.mapHom.mapComp_inv_hom β α
      rw [K.vcomp_assoc, ← K.vcomp_assoc (s2AdjConj l r (F.mapHom.mapCompInv β α)),
          ← s2AdjConj_vcomp, hInv, s2AdjConj_id, K.id_vcomp,
          s2AdjMul_inv_hom l r ε εInv (ι.counit.inv_hom ()) (F.F₂ β) (F.F₂ α)]
    μ_hom_inv := fun β α => by
      dsimp only [gpsLoop2Monoidal, grayLoop2Braided]
      have hHom : K.vcomp (F.mapHom.mapCompHom β α) (F.mapHom.mapCompInv β α) = K.id₂ _ :=
        F.mapHom.mapComp_hom_inv β α
      rw [K.vcomp_assoc, ← K.vcomp_assoc (s2AdjMulHom l r ε (F.F₂ β) (F.F₂ α)),
          s2AdjMul_hom_inv l r ε εInv (ι.counit.hom_inv ()) (F.F₂ β) (F.F₂ α), K.id_vcomp,
          ← s2AdjConj_vcomp, hHom, s2AdjConj_id]
    μ_natural := fun Ψ Φ => by
      dsimp only [gpsLoop2Monoidal, grayLoop2Braided, TrihomomorphismData.F₃]
      have hNat : K.vcomp (F.mapHom.mapHom2 ((T.hom pt pt).hcomp Ψ Φ)) (F.mapHom.mapCompHom _ _) =
          K.vcomp (F.mapHom.mapCompHom _ _) (K.hcomp (F.mapHom.mapHom2 Ψ) (F.mapHom.mapHom2 Φ)) :=
        F.mapHom.mapComp_natural Ψ Φ
      change K.vcomp (s2AdjConj l r (F.mapHom.mapHom2 ((T.hom pt pt).hcomp Ψ Φ)))
          (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom _ _)) (s2AdjMulHom l r ε (F.F₂ _) (F.F₂ _))) =
        K.vcomp (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom _ _)) (s2AdjMulHom l r ε (F.F₂ _) (F.F₂ _)))
          (K.hcomp (s2AdjConj l r (F.mapHom.mapHom2 Ψ)) (s2AdjConj l r (F.mapHom.mapHom2 Φ)))
      rw [← K.vcomp_assoc, ← s2AdjConj_vcomp, hNat,
          s2AdjConj_vcomp, K.vcomp_assoc, s2AdjMul_natural l r ε (F.F₃ Ψ) (F.F₃ Φ),
          ← K.vcomp_assoc]
    map_assoc := fun γ β α => by
      change K.vcomp (s2AdjConj l r (F.F₃ ((T.hom pt pt).assocHom γ β α)))
        (K.vcomp (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom ((T.hom pt pt).comp₁ γ β) α))
            (s2AdjMulHom l r ε (F.F₂ ((T.hom pt pt).comp₁ γ β)) (F.F₂ α)))
          (K.hcomp (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom γ β))
              (s2AdjMulHom l r ε (F.F₂ γ) (F.F₂ β)))
            (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ α) l))))) =
        K.vcomp (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom γ ((T.hom pt pt).comp₁ β α)))
            (s2AdjMulHom l r ε (F.F₂ γ) (F.F₂ ((T.hom pt pt).comp₁ β α))))
          (K.vcomp (K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ γ) l)))
              (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom β α))
                (s2AdjMulHom l r ε (F.F₂ β) (F.F₂ α))))
            (K.eqToHom₂ (K.assoc₁ (K.comp₁ r (K.comp₁ (F.F₂ γ) l))
              (K.comp₁ r (K.comp₁ (F.F₂ β) l)) (K.comp₁ r (K.comp₁ (F.F₂ α) l)))))
      have hL : K.hcomp (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom γ β))
            (s2AdjMulHom l r ε (F.F₂ γ) (F.F₂ β))) (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ α) l))) =
          K.vcomp (K.hcomp (s2AdjConj l r (F.mapHom.mapCompHom γ β)) (s2AdjConj l r (K.id₂ (F.F₂ α))))
            (K.hcomp (s2AdjMulHom l r ε (F.F₂ γ) (F.F₂ β)) (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ α) l)))) := by
        rw [s2AdjConj_id, K.interchange, K.id_vcomp]
      have hR : K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ γ) l)))
            (K.vcomp (s2AdjConj l r (F.mapHom.mapCompHom β α))
              (s2AdjMulHom l r ε (F.F₂ β) (F.F₂ α))) =
          K.vcomp (K.hcomp (s2AdjConj l r (K.id₂ (F.F₂ γ))) (s2AdjConj l r (F.mapHom.mapCompHom β α)))
            (K.hcomp (K.id₂ (K.comp₁ r (K.comp₁ (F.F₂ γ) l))) (s2AdjMulHom l r ε (F.F₂ β) (F.F₂ α))) := by
        rw [s2AdjConj_id, K.interchange, K.id_vcomp]
      rw [hL, hR]
      simp only [K.vcomp_assoc]
      rw [← K.vcomp_assoc (s2AdjMulHom l r ε (F.F₂ ((T.hom pt pt).comp₁ γ β)) (F.F₂ α)),
          ← s2AdjMul_natural l r ε (F.mapHom.mapCompHom γ β) (K.id₂ (F.F₂ α)),
          ← K.vcomp_assoc (s2AdjMulHom l r ε (F.F₂ γ) (F.F₂ ((T.hom pt pt).comp₁ β α))),
          ← s2AdjMul_natural l r ε (K.id₂ (F.F₂ γ)) (F.mapHom.mapCompHom β α)]
      simp only [← K.vcomp_assoc]
      rw [← s2AdjConj_vcomp, ← s2AdjConj_vcomp, ← s2AdjConj_vcomp]
      have hAssocF :
          K.vcomp (F.F₃ ((T.hom pt pt).assocHom γ β α))
            (K.vcomp (F.mapHom.mapCompHom ((T.hom pt pt).comp₁ γ β) α)
              (K.hcomp (F.mapHom.mapCompHom γ β) (K.id₂ (F.F₂ α)))) =
          K.vcomp (F.mapHom.mapCompHom γ ((T.hom pt pt).comp₁ β α))
            (K.vcomp (K.hcomp (K.id₂ (F.F₂ γ)) (F.mapHom.mapCompHom β α))
              (K.eqToHom₂ (K.assoc₁ (F.F₂ γ) (F.F₂ β) (F.F₂ α)))) :=
        F.mapHom.map_assoc γ β α
      rw [K.vcomp_assoc (F.F₃ ((T.hom pt pt).assocHom γ β α)), hAssocF,
          s2AdjConj_vcomp, s2AdjConj_vcomp, K.vcomp_assoc, K.vcomp_assoc,
          K.vcomp_assoc (s2AdjConj l r (K.hcomp (K.id₂ (F.F₂ γ)) (F.mapHom.mapCompHom β α))),
          s2AdjMul_assoc l r ε (F.F₂ γ) (F.F₂ β) (F.F₂ α)]
      simp only [← K.vcomp_assoc, ← s2AdjConj_vcomp]
      rfl
  }

/-- **Headline Theorem — Baez–Dolan Periodic Table (n = 3, k = 2) for Weak GPS Tricategories:**
Every weak `GPSTricategory` `T` at any basepoint `pt : T.Obj` constructively yields
a full **`BraidedMonoidalCat`** on its 2-endomorphisms `T.Hom₂ (T.id₁ pt) (T.id₁ pt)`
and 3-cells `T.Hom₃ α β`, satisfying Mac Lane pentagon, triangle, and **both weak
hexagon identities**, where the braiding is pulled back from the Gray interchanger
`(st T).inter` via `TriDHTT.gpsCoherence T`. -/
def gpsLoop2Braided (T : GPSTricategory) (pt : T.Obj) : BraidedMonoidalCat :=
  pullbackBraiding (triequivLoop2Functor (gpsCoherence T) pt)

/-- **Corollary (1-Object, 1-1-Cell Weak GPS Tricategory → Braided Monoidal Category):**
Every 1-object, 1-1-cell weak `GPSTricategory` `T` yields a constructive
`BraidedMonoidalCat` on its 2-cells and 3-cells. -/
def oneObjOne1Cell_braided (T : GPSTricategory)
    (h0 : IsOneObjGPS T) (_h1 : IsOne1CellGPS T h0) : BraidedMonoidalCat :=
  gpsLoop2Braided T h0.pt

/-- Every 2-cell `α : T.Hom₂ f g` between arbitrary objects and 1-cells of a
1-object, 1-1-cell weak `GPSTricategory` canonically lands in `oneObjOne1Cell_braided T h0 h1`. -/
def oneObjOne1Cell_toObj {T : GPSTricategory} (h0 : IsOneObjGPS T) (h1 : IsOne1CellGPS T h0)
    {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (oneObjOne1Cell_braided T h0 h1).Obj :=
  let ha : a = h0.pt := h0.uniq a
  let hb : b = h0.pt := h0.uniq b
  match a, b, ha, hb, f, g, α with
  | _, _, rfl, rfl, f, g, α =>
    let hf : f = T.id₁ h0.pt := h1.uniq1 f
    let hg : g = T.id₁ h0.pt := h1.uniq1 g
    match f, g, hf, hg, α with
    | _, _, rfl, rfl, α => α

end GPSLoop2

/-! ## Section 6: Part (c) — Concrete Non-Symmetric Witness (`braidPhaseGray`, `braidPhaseGPS`)
Proving Genuine Braiding (`Σ_{1,1} ≠ Σ⁻¹_{1,1}`, `¬ IsSymmetric`) -/

/-- Any `StrictBraidedMonoidalCat` embeds canonically as a `BraidedMonoidalCat`. -/
def StrictBraidedMonoidalCat.toBraidedMonoidalCat (N : StrictBraidedMonoidalCat)
    (hAssocNat : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : N.Obj}
      (f : N.Hom x₁ x₂) (g : N.Hom y₁ y₂) (h : N.Hom z₁ z₂),
      N.comp (N.tensorHom f (N.tensorHom g h)) (N.eqToHom (N.tensor_assoc x₁ y₁ z₁)) =
        N.comp (N.eqToHom (N.tensor_assoc x₂ y₂ z₂)) (N.tensorHom (N.tensorHom f g) h))
    (hLeftNat : ∀ {x y : N.Obj} (f : N.Hom x y),
      N.comp f (N.eqToHom (N.unit_tensor x)) =
        N.comp (N.eqToHom (N.unit_tensor y)) (N.tensorHom (N.id N.tensorUnit) f))
    (hRightNat : ∀ {x y : N.Obj} (f : N.Hom x y),
      N.comp f (N.eqToHom (N.tensor_unit x)) =
        N.comp (N.eqToHom (N.tensor_unit y)) (N.tensorHom f (N.id N.tensorUnit)))
    (hPent : ∀ (w x y z : N.Obj),
      N.comp (N.tensorHom (N.id w) (N.eqToHom (N.tensor_assoc x y z)))
        (N.comp (N.eqToHom (N.tensor_assoc w (N.tensorObj x y) z))
          (N.tensorHom (N.eqToHom (N.tensor_assoc w x y)) (N.id z))) =
      N.comp (N.eqToHom (N.tensor_assoc w x (N.tensorObj y z)))
        (N.eqToHom (N.tensor_assoc (N.tensorObj w x) y z)))
    (hTri : ∀ (x y : N.Obj),
      N.comp (N.tensorHom (N.id x) (N.eqToHom (N.unit_tensor y)))
        (N.eqToHom (N.tensor_assoc x N.tensorUnit y)) =
      N.tensorHom (N.eqToHom (N.tensor_unit x)) (N.id y)) : BraidedMonoidalCat where
  Obj := N.Obj
  Hom := N.Hom
  id := N.id
  comp := N.comp
  id_comp := N.id_comp
  comp_id := N.comp_id
  comp_assoc := N.comp_assoc
  tensorObj := N.tensorObj
  tensorUnit := N.tensorUnit
  tensorHom := N.tensorHom
  tensor_id := N.tensor_id
  tensor_comp := N.tensor_comp
  assocHom x y z := N.eqToHom (N.tensor_assoc x y z)
  assocInv x y z := N.eqToHom (N.tensor_assoc x y z).symm
  assoc_inv_hom x y z := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p.symm) (N.eqToHom p) = N.id u := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  assoc_hom_inv x y z := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p) (N.eqToHom p.symm) = N.id v := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  assoc_natural := hAssocNat
  leftUnitorHom x := N.eqToHom (N.unit_tensor x)
  leftUnitorInv x := N.eqToHom (N.unit_tensor x).symm
  leftUnitor_inv_hom x := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p.symm) (N.eqToHom p) = N.id u := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  leftUnitor_hom_inv x := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p) (N.eqToHom p.symm) = N.id v := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  leftUnitor_natural := hLeftNat
  rightUnitorHom x := N.eqToHom (N.tensor_unit x)
  rightUnitorInv x := N.eqToHom (N.tensor_unit x).symm
  rightUnitor_inv_hom x := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p.symm) (N.eqToHom p) = N.id u := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  rightUnitor_hom_inv x := by
    have gen : ∀ {u v : N.Obj} (p : u = v), N.comp (N.eqToHom p) (N.eqToHom p.symm) = N.id v := by
      intro u v p; cases p; rw [N.eqToHom_refl, N.id_comp]
    exact gen _
  rightUnitor_natural := hRightNat
  pentagon := hPent
  triangle := hTri
  braid := N.braid
  braidInv := N.braidInv
  braid_inv_hom := N.braid_inv_comp
  braid_hom_inv := N.braid_comp_inv
  braid_natural := N.braid_natural
  hexagon₁ := N.hexagon₁
  hexagon₂ := N.hexagon₂

/-- Canonical `BraidedMonoidalCat` view of `grayLoop2Braided G pt`. -/
def grayLoop2BraidedWeak (G : GrayCategory) (pt : G.Obj) : BraidedMonoidalCat :=
  (grayLoop2Braided G pt).toBraidedMonoidalCat
    (fun f g h => ((G.hom pt pt).hcomp_assoc f g h).symm)
    (fun f => ((G.hom pt pt).id_hcomp f).symm)
    (fun f => ((G.hom pt pt).hcomp_id_right f).symm)
    (fun w x y z => (Bicategory.ofStrict2Cat (G.hom pt pt)).pentagon w x y z)
    (fun x y => (Bicategory.ofStrict2Cat (G.hom pt pt)).triangle x y)

namespace BraidPhase

/-- 3-cells of the `ℤ`-phase braided Gray-category: an integer phase `s : Int`
witnessing equality of source and target 2-cells `p, q : Int`. -/
def Phase3 (p q : Int) : Type :=
  { _s : Int // p = q }

theorem Phase3.ext {p q : Int} {Φ Ψ : Phase3 p q} (h : Φ.1 = Ψ.1) : Φ = Ψ :=
  Subtype.ext h

def id₃ (p : Int) : Phase3 p p := ⟨0, rfl⟩

def vcomp₃ {p q r : Int} (Ψ : Phase3 q r) (Φ : Phase3 p q) : Phase3 p r :=
  ⟨Ψ.1 + Φ.1, Φ.2.trans Ψ.2⟩

def hcomp₃ {p₁ p₂ q₁ q₂ : Int} (Ψ : Phase3 p₂ q₂) (Φ : Phase3 p₁ q₁) :
    Phase3 (p₂ + p₁) (q₂ + q₁) :=
  ⟨Ψ.1 + Φ.1, by rw [Φ.2, Ψ.2]⟩

/-- Hom strict 2-category core of `braidPhaseGray`: 1 1-cell (`Unit`), 2-cells `Int`
under `+`, 3-cells `Phase3`. -/
abbrev homCore : Strict2CatCore where
  Obj := Unit
  Hom _ _ := Int
  Hom2 {_ _} p q := Phase3 p q
  id₁ _ := 0
  comp₁ b a := b + a
  id_comp₁ a := Int.zero_add a
  comp₁_id b := Int.add_zero b
  assoc₁ c b a := Int.add_assoc c b a
  id₂ p := id₃ p
  vcomp Ψ Φ := vcomp₃ Ψ Φ
  id_vcomp Φ := Phase3.ext (Int.zero_add Φ.1)
  vcomp_id Φ := Phase3.ext (Int.add_zero Φ.1)
  vcomp_assoc Θ Ψ Φ := Phase3.ext (Int.add_assoc Θ.1 Ψ.1 Φ.1)
  hcomp Ψ Φ := hcomp₃ Ψ Φ
  hcomp_id _ _ := Phase3.ext rfl
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := Phase3.ext (by
    change (Ψ₂.1 + Φ₂.1) + (Ψ₁.1 + Φ₁.1) = (Ψ₂.1 + Ψ₁.1) + (Φ₂.1 + Φ₁.1)
    omega)

@[simp] theorem homCore_eqToHom₁ {p q : Unit} (h : p = q) :
    homCore.eqToHom₁ h = 0 := by
  cases h; rfl

@[simp] theorem homCore_eqToHom₂ {p q : Unit} {α β : Int} (h : α = β) :
    (homCore.eqToHom₂ (f := p) (g := q) h).1 = 0 := by
  cases h; rfl

abbrev homStrict2Cat : Strict2Cat where
  toStrict2CatCore := homCore
  id_hcomp Φ := Phase3.ext (by
    change (homCore.eqToHom₂ _).1 + (0 + Φ.1) = Φ.1 + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega)
  hcomp_id_right Φ := Phase3.ext (by
    change (homCore.eqToHom₂ _).1 + (Φ.1 + 0) = Φ.1 + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega)
  hcomp_assoc Θ Ψ Φ := Phase3.ext (by
    change (homCore.eqToHom₂ _).1 + ((Θ.1 + Ψ.1) + Φ.1) =
           (Θ.1 + (Ψ.1 + Φ.1)) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega)

/-- The **non-symmetric** Gray interchanger `Σ_{b, a} : b + a ⇛ a + b` has integer phase `b * a`. -/
def inter (b a : Int) : Phase3 (b + a) (a + b) :=
  ⟨b * a, Int.add_comm b a⟩

/-- Its inverse `Σ⁻¹_{b, a} : a + b ⇛ b + a` has integer phase `-(b * a)` (≠ `b * a` for `b = a = 1`!). -/
def interInv (b a : Int) : Phase3 (a + b) (b + a) :=
  ⟨-(b * a), Int.add_comm a b⟩

/-- **The Concrete Non-Symmetric 1-Object, 1-1-Cell `GrayCategory` (`braidPhaseGray`):**
Models the universal abelian `q`-braided monoidal category (`R_{b,a} = q^{b·a}`,
`R_{1,1} = q ≠ q⁻¹ = R⁻¹_{1,1}`). -/
abbrev braidPhaseGray : GrayCategory where
  Obj := Unit
  hom _ _ := homStrict2Cat
  id₁ _ := ()
  comp₁ _ _ := ()
  id_comp₁ _ := rfl
  comp₁_id _ := rfl
  assoc₁ _ _ _ := rfl
  whiskerL₂ := fun {_ _ _} _ {_ _} a => a
  whiskerR₂ := fun {_ _ _ _ _} b _ => b
  whiskerL₃ := fun {_ _ _} _ {_ _ _ _} Φ => Φ
  whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ _ => Ψ
  whiskerL₂_id := by intro _ _ _ _ _; rfl
  whiskerL₂_comp := by intro _ _ _ _ _ _ _ _ _; rfl
  whiskerL₃_id := by intro _ _ _ _ _ _ _; exact Phase3.ext rfl
  whiskerL₃_vcomp := by intro _ _ _ _ _ _ _ _ _ _ _; exact Phase3.ext rfl
  whiskerL₃_hcomp := by
    intro _ _ _ _ _ _ _ _ _ _ _ Ψ Φ
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (Ψ.1 + Φ.1) = (Ψ.1 + Φ.1) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  whiskerR₂_id := by intro _ _ _ _ _; rfl
  whiskerR₂_comp := by intro _ _ _ _ _ _ _ _ _; rfl
  whiskerR₃_id := by intro _ _ _ _ _ _ _; exact Phase3.ext rfl
  whiskerR₃_vcomp := by intro _ _ _ _ _ _ _ _ _ _ _; exact Phase3.ext rfl
  whiskerR₃_hcomp := by
    intro _ _ _ _ _ _ _ _ _ _ Ψ Φ _
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (Ψ.1 + Φ.1) = (Ψ.1 + Φ.1) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  id_whiskerL₂ := by intro _ _ _ _ a; exact (Int.zero_add a).trans (Int.add_zero a).symm
  whiskerR_id₂ := by intro _ _ _ _ b; exact (Int.zero_add b).trans (Int.add_zero b).symm
  comp_whiskerL₂ := by intro _ _ _ _ _ _ _ _ a; exact (Int.zero_add a).trans (Int.add_zero a).symm
  whiskerR_comp₂ := by intro _ _ _ _ _ _ γ _ _; exact (Int.zero_add γ).trans (Int.add_zero γ).symm
  whisker_mid₂ := by intro _ _ _ _ _ _ _ β _; exact (Int.zero_add β).trans (Int.add_zero β).symm
  id_whiskerL₃ := by
    intro _ _ _ _ _ _ Φ
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + Φ.1) = (Φ.1 + 0) + (homCore.eqToHom₂ _).1
    erw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  whiskerR_id₃ := by
    intro _ _ _ _ _ _ Ψ
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + Ψ.1) = (Ψ.1 + 0) + (homCore.eqToHom₂ _).1
    erw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  comp_whiskerL₃ := by
    intro _ _ _ _ _ _ _ _ _ _ Φ
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + Φ.1) = (Φ.1 + 0) + (homCore.eqToHom₂ _).1
    erw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  whiskerR_comp₃ := by
    intro _ _ _ _ _ _ _ _ Θ _ _
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + Θ.1) = (Θ.1 + 0) + (homCore.eqToHom₂ _).1
    erw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  whisker_mid₃ := by
    intro _ _ _ _ _ _ _ _ _ Ψ _
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + Ψ.1) = (Ψ.1 + 0) + (homCore.eqToHom₂ _).1
    erw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  inter := fun {_ _ _ _ _ _ _} b a => inter b a
  interInv := fun {_ _ _ _ _ _ _} b a => interInv b a
  inter_inv_comp := by
    intro _ _ _ _ _ _ _ b a
    apply Phase3.ext
    exact Int.add_left_neg (b * a)
  inter_comp_inv := by
    intro _ _ _ _ _ _ _ b a
    apply Phase3.ext
    exact Int.add_right_neg (b * a)
  inter_natural := by
    intro _ _ _ _ _ _ _ _ _ _ _ Ψ Φ
    cases Ψ with | mk sΨ hΨ =>
    cases Φ with | mk sΦ hΦ =>
    subst hΨ; subst hΦ
    apply Phase3.ext
    change (sΦ + sΨ) + _ = _ + (sΨ + sΦ)
    rw [Int.add_comm sΦ sΨ, Int.add_comm]
  inter_id_left := by
    intro _ _ _ _ _ _ a
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 * a) = (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, Int.zero_mul]; rfl
  inter_id_right := by
    intro _ _ _ _ _ b _
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (b * 0) = (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, Int.mul_zero]; rfl
  inter_comp_left := by
    intro _ _ _ _ _ _ _ _ b₂ b₁ a
    apply Phase3.ext
    change (b₂ + b₁) * a =
      (homCore.eqToHom₂ _).1 + ((b₂ * a + 0) + ((homCore.eqToHom₂ _).1 + ((0 + b₁ * a) + (homCore.eqToHom₂ _).1)))
    rw [homCore_eqToHom₂, homCore_eqToHom₂, homCore_eqToHom₂, Int.add_mul,
        Int.zero_add, Int.add_zero, Int.zero_add, Int.zero_add, Int.add_zero]
  inter_comp_right := by
    intro _ _ _ _ _ _ _ _ b a₂ a₁
    apply Phase3.ext
    change b * (a₂ + a₁) =
      (homCore.eqToHom₂ _).1 + ((0 + b * a₁) + ((homCore.eqToHom₂ _).1 + ((b * a₂ + 0) + (homCore.eqToHom₂ _).1)))
    rw [homCore_eqToHom₂, homCore_eqToHom₂, homCore_eqToHom₂, Int.mul_add,
        Int.zero_add, Int.zero_add, Int.zero_add, Int.add_zero, Int.add_zero, Int.add_comm]
  inter_whiskerL := by
    intro _ _ _ _ _ _ _ _ _ b a
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + b * a) = (b * a + 0) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  inter_whiskerR := by
    intro _ _ _ _ _ _ _ _ b a _
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + b * a) = (b * a + 0) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega
  inter_whiskerMid := by
    intro _ _ _ _ _ _ c _ _ _ a
    apply Phase3.ext
    change (homCore.eqToHom₂ _).1 + (0 + c * a) = (c * a + 0) + (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]; omega

/-- `braidPhaseGray` has a unique object (Gray-monoid). -/
def braidPhase_isOneObj : IsOneObjGray braidPhaseGray :=
  ⟨(), fun _ => rfl⟩

/-- `braidPhaseGray` also has a unique 1-cell. -/
theorem braidPhase_isOne1Cell : IsOne1CellGray braidPhaseGray braidPhase_isOneObj :=
  ⟨fun _ => rfl⟩

/-- **Anti-Vacuity Witness (c.1) — Genuine Non-Symmetry of the Gray Interchanger:**
In `braidPhaseGray`, `Σ_{1, 1} ≠ Σ⁻¹_{1, 1}` (since `1 ≠ -1` in `ℤ`). -/
theorem braidPhase_inter_ne_inv :
    braidPhaseGray.inter (a := ()) (b := ()) (c := ()) (g := ()) (g' := ()) (f := ()) (f' := ())
      (1 : Int) (1 : Int) ≠
    braidPhaseGray.interInv (a := ()) (b := ()) (c := ()) (g := ()) (g' := ()) (f := ()) (f' := ())
      (1 : Int) (1 : Int) := by
  intro h
  have h1 : (braidPhaseGray.inter (a := ()) (b := ()) (c := ()) (g := ()) (g' := ()) (f := ()) (f' := ())
      (1 : Int) (1 : Int)).1 =
      (braidPhaseGray.interInv (a := ()) (b := ()) (c := ()) (g := ()) (g' := ()) (f := ()) (f' := ())
      (1 : Int) (1 : Int)).1 := congrArg Subtype.val h
  change (1 : Int) * 1 = -(1 * 1) at h1
  omega

/-- **Anti-Vacuity Witness (c.2) — Genuine Braided (Non-Symmetric) Monoidal Category:**
The double delooping `grayLoop2BraidedWeak braidPhaseGray ()` is **not symmetric**:
the double braiding `c_{1,1} ∘ c_{1,1}` has phase `2 ≠ 0`, so `¬ IsSymmetric`. -/
theorem braidPhase_not_symmetric :
    ¬ (grayLoop2BraidedWeak braidPhaseGray ()).IsSymmetric := by
  intro hSym
  have h11 := hSym (1 : Int) (1 : Int)
  have hVal : ((grayLoop2BraidedWeak braidPhaseGray ()).comp
      ((grayLoop2BraidedWeak braidPhaseGray ()).braid (1 : Int) (1 : Int))
      ((grayLoop2BraidedWeak braidPhaseGray ()).braid (1 : Int) (1 : Int))).1 =
    ((grayLoop2BraidedWeak braidPhaseGray ()).id
      ((grayLoop2BraidedWeak braidPhaseGray ()).tensorObj (1 : Int) (1 : Int))).1 :=
    congrArg Subtype.val h11
  change (((homCore.eqToHom₂ _).1 + (((0 + 1 * 1) + 0) + (homCore.eqToHom₂ _).1)) +
          ((homCore.eqToHom₂ _).1 + (((0 + 1 * 1) + 0) + (homCore.eqToHom₂ _).1))) = 0 at hVal
  rw [homCore_eqToHom₂, homCore_eqToHom₂] at hVal
  omega

/-- **End-to-End Weak `GPSTricategory` Instantiation (`braidPhaseGPS`):**
`braidPhaseGray.toGPSTricategory` is a genuine 1-object, 1-1-cell weak `GPSTricategory`
that strictifies via `oneObj_strictifies_to_grayMonoid` to a Gray-monoid and yields a
constructive `BraidedMonoidalCat` via `oneObjOne1Cell_braided`. -/
def braidPhaseGPS : GPSTricategory :=
  braidPhaseGray.toGPSTricategory

def braidPhaseGPS_isOneObj : IsOneObjGPS braidPhaseGPS :=
  ⟨(), fun _ => rfl⟩

theorem braidPhaseGPS_isOne1Cell : IsOne1CellGPS braidPhaseGPS braidPhaseGPS_isOneObj :=
  ⟨fun _ => rfl⟩

/-- Instantiation of Part (a) on `braidPhaseGPS`. -/
def braidPhaseGPS_strictified :
    Σ' (_ : IsOneObjGray (st braidPhaseGPS)), Triequivalence braidPhaseGPS (st braidPhaseGPS).toGPSTricategory :=
  oneObj_strictifies_to_grayMonoid braidPhaseGPS braidPhaseGPS_isOneObj

/-- Instantiation of Part (b) on `braidPhaseGPS`. -/
def braidPhaseGPS_braided : BraidedMonoidalCat :=
  oneObjOne1Cell_braided braidPhaseGPS braidPhaseGPS_isOneObj braidPhaseGPS_isOne1Cell

end BraidPhase

end TriDHTT.Frontier
