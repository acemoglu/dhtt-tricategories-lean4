/-
  TriDHTT — Biequivalences of Weak Bicategories (`Biequivalence`)
  Constructive definition of biequivalences between weak bicategories
  (Gordon–Power–Street 1995; Gurski 2013 Ch. 2), together with
  `PseudonaturalAdjointEquiv.refl`, `PseudonaturalAdjointEquiv.symm`,
  `Biequivalence.id`, and `Biequivalence.symm`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Pseudofunctor

set_option autoImplicit false

namespace TriDHTT

/-! ## 1. Modification & Invertible Modification Helpers -/

namespace Modification

/-- Identity modification `id_θ : θ ⇛ θ`. -/
def id {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) : Modification θ θ where
  app a := C.id₂ (θ.app a)
  naturality f := by
    rw [C.hcomp_id, C.hcomp_id, C.id_vcomp, C.vcomp_id]

/-- Vertical composition of modifications `n • m : θ ⇛ ζ`. -/
def vcomp {B C : Bicategory} {F G : Pseudofunctor B C}
    {θ η ζ : PseudonaturalTrans F G}
    (n : Modification η ζ) (m : Modification θ η) : Modification θ ζ where
  app a := C.vcomp (n.app a) (m.app a)
  naturality f := by
    have hL : C.hcomp (C.id₂ (G.mapHom f)) (C.vcomp (n.app _) (m.app _)) =
        C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (n.app _))
          (C.hcomp (C.id₂ (G.mapHom f)) (m.app _)) := by
      rw [C.interchange, C.id_vcomp]
    have hR : C.hcomp (C.vcomp (n.app _) (m.app _)) (C.id₂ (F.mapHom f)) =
        C.vcomp (C.hcomp (n.app _) (C.id₂ (F.mapHom f)))
          (C.hcomp (m.app _) (C.id₂ (F.mapHom f))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hL, hR, C.vcomp_assoc, m.naturality f, ← C.vcomp_assoc, n.naturality f, C.vcomp_assoc]

end Modification

namespace InvertibleModification

/-- Identity invertible modification `θ ≅ θ`. -/
def id {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) : InvertibleModification θ θ where
  hom := Modification.id θ
  inv := Modification.id θ
  inv_hom _ := C.id_vcomp _
  hom_inv _ := C.id_vcomp _

/-- Inverse of an invertible modification `(m : θ ≅ η)⁻¹ : η ≅ θ`. -/
def symm {B C : Bicategory} {F G : Pseudofunctor B C}
    {θ η : PseudonaturalTrans F G}
    (m : InvertibleModification θ η) : InvertibleModification η θ where
  hom := m.inv
  inv := m.hom
  inv_hom := m.hom_inv
  hom_inv := m.inv_hom

/-- Vertical composition of invertible modifications. -/
def vcomp {B C : Bicategory} {F G : Pseudofunctor B C}
    {θ η ζ : PseudonaturalTrans F G}
    (n : InvertibleModification η ζ) (m : InvertibleModification θ η) :
    InvertibleModification θ ζ where
  hom := n.hom.vcomp m.hom
  inv := m.inv.vcomp n.inv
  inv_hom a := by
    change C.vcomp (C.vcomp (m.inv.app a) (n.inv.app a)) (C.vcomp (n.hom.app a) (m.hom.app a)) = _
    rw [C.vcomp_assoc, ← C.vcomp_assoc (n.inv.app a), n.inv_hom a, C.id_vcomp, m.inv_hom a]
  hom_inv a := by
    change C.vcomp (C.vcomp (n.hom.app a) (m.hom.app a)) (C.vcomp (m.inv.app a) (n.inv.app a)) = _
    rw [C.vcomp_assoc, ← C.vcomp_assoc (m.hom.app a), m.hom_inv a, C.id_vcomp, n.hom_inv a]

end InvertibleModification

/-! ## 2. Pseudonatural Adjoint Equivalence Constructors (`refl`, `symm`) -/

namespace PseudonaturalAdjointEquiv

/-- Helper: if a 5-fold vertical composite of 2-isomorphisms equals `id₂`,
then the reverse composite of their inverses also equals `id₂`. -/
private theorem vcomp_five_inv {B : Bicategory} {a b : B.Obj}
    {f₀ f₁ f₂ f₃ f₄ : B.Hom a b}
    (u₅ : B.Hom2 f₄ f₀) (v₅ : B.Hom2 f₀ f₄)
    (u₄ : B.Hom2 f₃ f₄) (v₄ : B.Hom2 f₄ f₃)
    (u₃ : B.Hom2 f₂ f₃) (v₃ : B.Hom2 f₃ f₂)
    (u₂ : B.Hom2 f₁ f₂) (v₂ : B.Hom2 f₂ f₁)
    (u₁ : B.Hom2 f₀ f₁) (v₁ : B.Hom2 f₁ f₀)
    (h₅ : B.vcomp v₅ u₅ = B.id₂ f₄)
    (h₄ : B.vcomp v₄ u₄ = B.id₂ f₃)
    (h₃ : B.vcomp v₃ u₃ = B.id₂ f₂)
    (h₂ : B.vcomp v₂ u₂ = B.id₂ f₁)
    (h₁ : B.vcomp v₁ u₁ = B.id₂ f₀)
    (hprod : B.vcomp u₅ (B.vcomp u₄ (B.vcomp u₃ (B.vcomp u₂ u₁))) = B.id₂ f₀) :
    B.vcomp v₁ (B.vcomp v₂ (B.vcomp v₃ (B.vcomp v₄ v₅))) = B.id₂ f₀ := by
  have h := congrArg (B.vcomp (B.vcomp v₁ (B.vcomp v₂ (B.vcomp v₃ (B.vcomp v₄ v₅))))) hprod
  rw [B.vcomp_id] at h
  simp only [B.vcomp_assoc] at h
  rw [← B.vcomp_assoc v₅ u₅, h₅, B.id_vcomp,
      ← B.vcomp_assoc v₄ u₄, h₄, B.id_vcomp,
      ← B.vcomp_assoc v₃ u₃, h₃, B.id_vcomp,
      ← B.vcomp_assoc v₂ u₂, h₂, B.id_vcomp,
      h₁] at h
  exact h.symm

/-- Symmetry of a `PseudonaturalAdjointEquiv`: `(F ≃ G) → (G ≃ F)`.
Inverts the unit and counit modifications and deduces both triangle identities
directly by inverting the 5-fold vertical composites of `e.triangle_right` and
`e.triangle_left`. -/
def symm {B C : Bicategory} {F G : Pseudofunctor B C}
    (e : PseudonaturalAdjointEquiv F G) : PseudonaturalAdjointEquiv G F where
  toFun := e.invFun
  invFun := e.toFun
  unit := e.counit.symm
  counit := e.unit.symm
  triangle_left a :=
    vcomp_five_inv
      (C.rightUnitorHom (e.invFun.app a)) (C.rightUnitorInv (e.invFun.app a))
      (C.hcomp (C.id₂ (e.invFun.app a)) (e.counit.hom.app a))
      (C.hcomp (C.id₂ (e.invFun.app a)) (e.counit.inv.app a))
      (C.assocHom (e.invFun.app a) (e.toFun.app a) (e.invFun.app a))
      (C.assocInv (e.invFun.app a) (e.toFun.app a) (e.invFun.app a))
      (C.hcomp (e.unit.hom.app a) (C.id₂ (e.invFun.app a)))
      (C.hcomp (e.unit.inv.app a) (C.id₂ (e.invFun.app a)))
      (C.leftUnitorInv (e.invFun.app a)) (C.leftUnitorHom (e.invFun.app a))
      (C.rightUnitor_inv_hom _)
      ((C.interchange _ _ _ _).trans
        ((congrArg (fun z => C.hcomp z _) (C.id_vcomp _)).trans
          ((congrArg (C.hcomp _) (e.counit.inv_hom a)).trans (C.hcomp_id _ _))))
      (C.assoc_inv_hom _ _ _)
      ((C.interchange _ _ _ _).trans
        ((congrArg (fun z => C.hcomp _ z) (C.id_vcomp _)).trans
          ((congrArg (fun z => C.hcomp z _) (e.unit.inv_hom a)).trans (C.hcomp_id _ _))))
      (C.leftUnitor_hom_inv _)
      (e.triangle_right a)
  triangle_right a :=
    vcomp_five_inv
      (C.leftUnitorHom (e.toFun.app a)) (C.leftUnitorInv (e.toFun.app a))
      (C.hcomp (e.counit.hom.app a) (C.id₂ (e.toFun.app a)))
      (C.hcomp (e.counit.inv.app a) (C.id₂ (e.toFun.app a)))
      (C.assocInv (e.toFun.app a) (e.invFun.app a) (e.toFun.app a))
      (C.assocHom (e.toFun.app a) (e.invFun.app a) (e.toFun.app a))
      (C.hcomp (C.id₂ (e.toFun.app a)) (e.unit.hom.app a))
      (C.hcomp (C.id₂ (e.toFun.app a)) (e.unit.inv.app a))
      (C.rightUnitorInv (e.toFun.app a)) (C.rightUnitorHom (e.toFun.app a))
      (C.leftUnitor_inv_hom _)
      ((C.interchange _ _ _ _).trans
        ((congrArg (fun z => C.hcomp _ z) (C.id_vcomp _)).trans
          ((congrArg (fun z => C.hcomp z _) (e.counit.inv_hom a)).trans (C.hcomp_id _ _))))
      (C.assoc_hom_inv _ _ _)
      ((C.interchange _ _ _ _).trans
        ((congrArg (fun z => C.hcomp z _) (C.id_vcomp _)).trans
          ((congrArg (C.hcomp _) (e.unit.inv_hom a)).trans (C.hcomp_id _ _))))
      (C.rightUnitor_hom_inv _)
      (e.triangle_left a)

/-- Helper: left triangle identity for the identity 1-cell `id₁ x` with
`unit = λ⁻¹_{id₁ x}` and `counit = λ_{id₁ x}`. -/
private theorem id_triangle_left (C : Bicategory) (x : C.Obj) :
    C.vcomp (C.leftUnitorHom (C.id₁ x))
      (C.vcomp (C.hcomp (C.leftUnitorHom (C.id₁ x)) (C.id₂ (C.id₁ x)))
        (C.vcomp (C.assocInv (C.id₁ x) (C.id₁ x) (C.id₁ x))
          (C.vcomp (C.hcomp (C.id₂ (C.id₁ x)) (C.leftUnitorInv (C.id₁ x)))
            (C.rightUnitorInv (C.id₁ x))))) =
    C.id₂ (C.id₁ x) := by
  rw [← C.vcomp_assoc (C.hcomp (C.leftUnitorHom (C.id₁ x)) (C.id₂ (C.id₁ x))),
      ← C.leftUnitor_comp (C.id₁ x) (C.id₁ x),
      ← C.vcomp_assoc (C.leftUnitorHom (C.comp₁ (C.id₁ x) (C.id₁ x))),
      ← C.leftUnitor_natural (C.leftUnitorInv (C.id₁ x)),
      ← C.vcomp_assoc (C.leftUnitorHom (C.id₁ x)),
      ← C.vcomp_assoc (C.leftUnitorHom (C.id₁ x)),
      C.leftUnitor_hom_inv, C.id_vcomp,
      C.leftUnitor_id_eq_rightUnitor_id, C.rightUnitor_hom_inv]

/-- Helper: right triangle identity for the identity 1-cell `id₁ x` with
`unit = λ⁻¹_{id₁ x}` and `counit = λ_{id₁ x}`. -/
private theorem id_triangle_right (C : Bicategory) (x : C.Obj) :
    C.vcomp (C.rightUnitorHom (C.id₁ x))
      (C.vcomp (C.hcomp (C.id₂ (C.id₁ x)) (C.leftUnitorHom (C.id₁ x)))
        (C.vcomp (C.assocHom (C.id₁ x) (C.id₁ x) (C.id₁ x))
          (C.vcomp (C.hcomp (C.leftUnitorInv (C.id₁ x)) (C.id₂ (C.id₁ x)))
            (C.leftUnitorInv (C.id₁ x))))) =
    C.id₂ (C.id₁ x) := by
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ x)) (C.leftUnitorHom (C.id₁ x))),
      C.triangle (C.id₁ x) (C.id₁ x),
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (C.id₁ x)) (C.id₂ (C.id₁ x))),
      C.interchange, ← C.leftUnitor_id_eq_rightUnitor_id, C.leftUnitor_hom_inv,
      C.id_vcomp, C.hcomp_id, C.id_vcomp, C.leftUnitor_hom_inv]

/-- Helper: naturality of `λ⁻¹_{id}` as a modification `Id_F ⇛ Id_F • Id_F`. -/
private theorem leftUnitorInv_id_mod_nat (C : Bicategory) {x y : C.Obj} (f : C.Hom x y) :
    C.vcomp (C.hcomp (C.id₂ f) (C.leftUnitorInv (C.id₁ x)))
      (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)) =
    C.vcomp
      (C.vcomp (C.assocHom f (C.id₁ x) (C.id₁ x))
        (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)) (C.id₂ (C.id₁ x)))
          (C.vcomp (C.assocInv (C.id₁ y) f (C.id₁ x))
            (C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)))
              (C.assocHom (C.id₁ y) (C.id₁ y) f)))))
      (C.hcomp (C.leftUnitorInv (C.id₁ y)) (C.id₂ f)) := by
  have hR : C.hcomp (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)) (C.id₂ (C.id₁ x)) =
      C.vcomp (C.hcomp (C.rightUnitorInv f) (C.id₂ (C.id₁ x)))
        (C.hcomp (C.leftUnitorHom f) (C.id₂ (C.id₁ x))) := by
    rw [C.interchange, C.id_vcomp]
  have hL : C.hcomp (C.id₂ (C.id₁ y)) (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)) =
      C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv f))
        (C.hcomp (C.id₂ (C.id₁ y)) (C.leftUnitorHom f)) := by
    rw [C.interchange, C.id_vcomp]
  rw [hR, hL]
  simp only [C.vcomp_assoc]
  rw [← C.leftUnitorInv_comp (C.id₁ y) f,
      C.leftUnitorInv_natural (C.leftUnitorHom f)]
  have h_mid :
      C.vcomp (C.hcomp (C.leftUnitorHom f) (C.id₂ (C.id₁ x)))
        (C.vcomp (C.assocInv (C.id₁ y) f (C.id₁ x))
          (C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv f))
            (C.vcomp (C.leftUnitorInv f) (C.leftUnitorHom f)))) =
      C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f) := by
    rw [← C.vcomp_assoc (C.hcomp (C.leftUnitorHom f) (C.id₂ (C.id₁ x))),
        ← C.leftUnitor_comp f (C.id₁ x),
        ← C.vcomp_assoc (C.leftUnitorHom (C.comp₁ f (C.id₁ x))),
        ← C.leftUnitor_natural (C.rightUnitorInv f),
        C.vcomp_assoc, ← C.vcomp_assoc (C.leftUnitorHom f),
        C.leftUnitor_hom_inv, C.id_vcomp]
  rw [h_mid]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorInv f) (C.id₂ (C.id₁ x))),
      C.rightUnitorInv_natural (C.rightUnitorInv f),
      ← C.vcomp_assoc (C.assocHom f (C.id₁ x) (C.id₁ x)),
      ← C.vcomp_assoc (C.assocHom f (C.id₁ x) (C.id₁ x)),
      C.rightUnitorInv_comp f (C.id₁ x),
      ← C.vcomp_assoc (C.assocHom f (C.id₁ x) (C.id₁ x)),
      C.assoc_hom_inv, C.id_vcomp,
      ← C.leftUnitorInv_id_eq_rightUnitorInv_id, C.vcomp_assoc]

/-- Helper: naturality of `λ_{id}` as a modification `Id_F • Id_F ⇛ Id_F`. -/
private theorem leftUnitorHom_id_mod_nat (C : Bicategory) {x y : C.Obj} (f : C.Hom x y) :
    C.vcomp (C.hcomp (C.id₂ f) (C.leftUnitorHom (C.id₁ x)))
      (C.vcomp (C.assocHom f (C.id₁ x) (C.id₁ x))
        (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)) (C.id₂ (C.id₁ x)))
          (C.vcomp (C.assocInv (C.id₁ y) f (C.id₁ x))
            (C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f)))
              (C.assocHom (C.id₁ y) (C.id₁ y) f))))) =
    C.vcomp (C.vcomp (C.rightUnitorInv f) (C.leftUnitorHom f))
      (C.hcomp (C.leftUnitorHom (C.id₁ y)) (C.id₂ f)) := by
  have h := leftUnitorInv_id_mod_nat C f
  have h1 := congrArg (fun z => C.vcomp (C.hcomp (C.id₂ f) (C.leftUnitorHom (C.id₁ x)))
    (C.vcomp z (C.hcomp (C.leftUnitorHom (C.id₁ y)) (C.id₂ f)))) h
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ f) (C.leftUnitorHom (C.id₁ x)))
        (C.hcomp (C.id₂ f) (C.leftUnitorInv (C.id₁ x))),
      C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id, C.id_vcomp] at h1
  rw [C.interchange, C.leftUnitor_inv_hom, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h1
  rw [← C.vcomp_assoc (C.rightUnitorInv f)] at h1
  exact h1.symm

/-- Reflexivity: identity pseudonatural adjoint equivalence `F ≃ F`. -/
def refl {B C : Bicategory} (F : Pseudofunctor B C) :
    PseudonaturalAdjointEquiv F F where
  toFun := PseudonaturalTrans.id F
  invFun := PseudonaturalTrans.id F
  unit := {
    hom := {
      app := fun a => C.leftUnitorInv (C.id₁ (F.mapObj a))
      naturality := fun f => leftUnitorInv_id_mod_nat C (F.mapHom f)
    }
    inv := {
      app := fun a => C.leftUnitorHom (C.id₁ (F.mapObj a))
      naturality := fun f => leftUnitorHom_id_mod_nat C (F.mapHom f)
    }
    inv_hom := fun _ => C.leftUnitor_hom_inv _
    hom_inv := fun _ => C.leftUnitor_inv_hom _
  }
  counit := {
    hom := {
      app := fun a => C.leftUnitorHom (C.id₁ (F.mapObj a))
      naturality := fun f => leftUnitorHom_id_mod_nat C (F.mapHom f)
    }
    inv := {
      app := fun a => C.leftUnitorInv (C.id₁ (F.mapObj a))
      naturality := fun f => leftUnitorInv_id_mod_nat C (F.mapHom f)
    }
    inv_hom := fun _ => C.leftUnitor_inv_hom _
    hom_inv := fun _ => C.leftUnitor_hom_inv _
  }
  triangle_left a := id_triangle_left C (F.mapObj a)
  triangle_right a := id_triangle_right C (F.mapObj a)

end PseudonaturalAdjointEquiv

/-! ## 3. Biequivalence of Weak Bicategories -/

/-- A **biequivalence** `B ≃ C` between weak bicategories:
forward & inverse pseudofunctors together with unit and counit
`PseudonaturalAdjointEquiv`s. -/
structure Biequivalence (B C : Bicategory) where
  toFun : Pseudofunctor B C
  invFun : Pseudofunctor C B
  unit : PseudonaturalAdjointEquiv (Pseudofunctor.id B) (Pseudofunctor.comp invFun toFun)
  counit : PseudonaturalAdjointEquiv (Pseudofunctor.comp toFun invFun) (Pseudofunctor.id C)

namespace Biequivalence

/-- Symmetry of a biequivalence: `(B ≃ C) → (C ≃ B)`. -/
def symm {B C : Bicategory} (e : Biequivalence B C) : Biequivalence C B where
  toFun := e.invFun
  invFun := e.toFun
  unit := e.counit.symm
  counit := e.unit.symm

/-- Canonical pseudonatural transformation `Id_B ⇒ Id_B ∘ Id_B`. -/
private def idToIdComp (B : Bicategory) :
    PseudonaturalTrans (Pseudofunctor.id B) ((Pseudofunctor.id B).comp (Pseudofunctor.id B)) where
  app a := B.id₁ a
  natHom f := (PseudonaturalTrans.id (Pseudofunctor.id B)).natHom f
  natInv f := (PseudonaturalTrans.id (Pseudofunctor.id B)).natInv f
  nat_inv_hom f := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_inv_hom f
  nat_hom_inv f := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_hom_inv f
  nat_naturality α := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_naturality α
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
    rw [B.id_vcomp]
    exact (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_id a
  nat_comp g f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
    rw [B.id_vcomp]
    exact (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_comp g f

/-- Canonical pseudonatural transformation `Id_B ∘ Id_B ⇒ Id_B`. -/
private def idCompToId (B : Bicategory) :
    PseudonaturalTrans ((Pseudofunctor.id B).comp (Pseudofunctor.id B)) (Pseudofunctor.id B) where
  app a := B.id₁ a
  natHom f := (PseudonaturalTrans.id (Pseudofunctor.id B)).natHom f
  natInv f := (PseudonaturalTrans.id (Pseudofunctor.id B)).natInv f
  nat_inv_hom f := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_inv_hom f
  nat_hom_inv f := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_hom_inv f
  nat_naturality α := (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_naturality α
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
    rw [B.id_vcomp]
    exact (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_id a
  nat_comp g f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
    rw [B.id_vcomp]
    exact (PseudonaturalTrans.id (Pseudofunctor.id B)).nat_comp g f

/-- Identity biequivalence `B ≃ B`. -/
def id (B : Bicategory) : Biequivalence B B :=
  let u : PseudonaturalAdjointEquiv (Pseudofunctor.id B)
      ((Pseudofunctor.id B).comp (Pseudofunctor.id B)) := {
    toFun := idToIdComp B
    invFun := idCompToId B
    unit := {
      hom := {
        app := fun a => B.leftUnitorInv (B.id₁ a)
        naturality := fun f => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).unit.hom.naturality f
      }
      inv := {
        app := fun a => B.leftUnitorHom (B.id₁ a)
        naturality := fun f => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).unit.inv.naturality f
      }
      inv_hom := fun _ => B.leftUnitor_hom_inv _
      hom_inv := fun _ => B.leftUnitor_inv_hom _
    }
    counit := {
      hom := {
        app := fun a => B.leftUnitorHom (B.id₁ a)
        naturality := fun f => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).counit.hom.naturality f
      }
      inv := {
        app := fun a => B.leftUnitorInv (B.id₁ a)
        naturality := fun f => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).counit.inv.naturality f
      }
      inv_hom := fun _ => B.leftUnitor_inv_hom _
      hom_inv := fun _ => B.leftUnitor_hom_inv _
    }
    triangle_left := fun a => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).triangle_left a
    triangle_right := fun a => (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).triangle_right a
  }
  {
    toFun := Pseudofunctor.id B
    invFun := Pseudofunctor.id B
    unit := u
    counit := u.symm
  }

end Biequivalence

end TriDHTT
