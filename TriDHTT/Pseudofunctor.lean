/-
  TriDHTT — Weak Pseudofunctors, Pseudonatural Transformations,
  Modifications, and Pseudonatural Adjoint Equivalences (Bénabou / GPS / Gurski)
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Bicategory

set_option autoImplicit false

namespace TriDHTT

/-! ## 0. Kelly Coherence Lemmas for Weak Bicategories -/

namespace Bicategory

/-- Left cancellation of `id₂ (id₁ b) ⋆ _` via `leftUnitor_natural`. -/
theorem cancel_whiskerL_id (B : Bicategory) {a b : B.Obj} {f g : B.Hom a b}
    {α β : B.Hom2 f g} (h : B.hcomp (B.id₂ (B.id₁ b)) α = B.hcomp (B.id₂ (B.id₁ b)) β) :
    α = β := by
  have h1 := B.leftUnitor_natural α
  have h2 := B.leftUnitor_natural β
  rw [h] at h1
  have h3 := h1.trans h2.symm
  have h4 := congrArg (fun z => B.vcomp z (B.leftUnitorInv f)) h3
  rw [B.vcomp_assoc, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id, B.vcomp_id] at h4
  exact h4

/-- Right cancellation of `_ ⋆ id₂ (id₁ a)` via `rightUnitor_natural`. -/
theorem cancel_whiskerR_id (B : Bicategory) {a b : B.Obj} {f g : B.Hom a b}
    {α β : B.Hom2 f g} (h : B.hcomp α (B.id₂ (B.id₁ a)) = B.hcomp β (B.id₂ (B.id₁ a))) :
    α = β := by
  have h1 := B.rightUnitor_natural α
  have h2 := B.rightUnitor_natural β
  rw [h] at h1
  have h3 := h1.trans h2.symm
  have h4 := congrArg (fun z => B.vcomp z (B.rightUnitorInv f)) h3
  rw [B.vcomp_assoc, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id, B.vcomp_id] at h4
  exact h4

/-- Kelly's lemma 1: `λ_{g ∘ f} ∘ α_{id, g, f} = λ_g ⋆ id_f`. -/
theorem leftUnitor_comp_assoc (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.leftUnitorHom (B.comp₁ g f)) (B.assocHom (B.id₁ c) g f) =
      B.hcomp (B.leftUnitorHom g) (B.id₂ f) := by
  have hp := B.pentagon (B.id₁ c) (B.id₁ c) g f
  have hstep := congrArg (B.vcomp (B.hcomp (B.id₂ (B.id₁ c)) (B.leftUnitorHom (B.comp₁ g f)))) hp
  rw [← B.vcomp_assoc, B.interchange, B.id_vcomp] at hstep
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ c)) (B.leftUnitorHom (B.comp₁ g f))),
      B.triangle (B.id₁ c) (B.comp₁ g f)] at hstep
  have hnat_rho := B.assoc_natural (B.rightUnitorHom (B.id₁ c)) (B.id₂ g) (B.id₂ f)
  rw [B.hcomp_id] at hnat_rho
  rw [hnat_rho, ← B.triangle (B.id₁ c) g] at hstep
  have hfact : B.hcomp (B.vcomp (B.hcomp (B.id₂ (B.id₁ c)) (B.leftUnitorHom g))
        (B.assocHom (B.id₁ c) (B.id₁ c) g)) (B.id₂ f) =
      B.vcomp (B.hcomp (B.hcomp (B.id₂ (B.id₁ c)) (B.leftUnitorHom g)) (B.id₂ f))
        (B.hcomp (B.assocHom (B.id₁ c) (B.id₁ c) g) (B.id₂ f)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hfact, ← B.vcomp_assoc] at hstep
  have hstep2 := congrArg (fun z => B.vcomp z (B.hcomp (B.assocInv (B.id₁ c) (B.id₁ c) g) (B.id₂ f))) hstep
  rw [B.vcomp_assoc, B.vcomp_assoc, B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.vcomp_id,
      B.vcomp_assoc, B.vcomp_assoc, B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.vcomp_id] at hstep2
  rw [← B.assoc_natural (B.id₂ (B.id₁ c)) (B.leftUnitorHom g) (B.id₂ f)] at hstep2
  have hstep3 := congrArg (fun z => B.vcomp z (B.assocInv (B.id₁ c) (B.comp₁ (B.id₁ c) g) f)) hstep2
  rw [B.vcomp_assoc, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id, B.vcomp_id] at hstep3
  exact B.cancel_whiskerL_id hstep3

/-- `λ_{g ∘ f} = (λ_g ⋆ id_f) ∘ α⁻¹_{id, g, f}`. -/
theorem leftUnitor_comp (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.leftUnitorHom (B.comp₁ g f) =
      B.vcomp (B.hcomp (B.leftUnitorHom g) (B.id₂ f)) (B.assocInv (B.id₁ c) g f) := by
  have h := congrArg (fun z => B.vcomp z (B.assocInv (B.id₁ c) g f)) (B.leftUnitor_comp_assoc g f)
  rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at h
  exact h

/-- `λ⁻¹_{g ∘ f} = α_{id, g, f} ∘ (λ⁻¹_g ⋆ id_f)`. -/
theorem leftUnitorInv_comp (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.leftUnitorInv (B.comp₁ g f) =
      B.vcomp (B.assocHom (B.id₁ c) g f) (B.hcomp (B.leftUnitorInv g) (B.id₂ f)) := by
  have h1 := B.leftUnitor_comp g f
  have h2 := congrArg (fun z => B.vcomp (B.vcomp (B.assocHom (B.id₁ c) g f)
      (B.hcomp (B.leftUnitorInv g) (B.id₂ f))) (B.vcomp z (B.leftUnitorInv (B.comp₁ g f)))) h1
  rw [B.leftUnitor_hom_inv, B.vcomp_id] at h2
  rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv g) (B.id₂ f)),
      B.interchange, B.leftUnitor_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.assocHom _ g f), B.assoc_hom_inv, B.id_vcomp] at h2
  exact h2.symm

/-- Kelly's lemma 2: `(id_g ⋆ ρ_f) ∘ α_{g, f, id} = ρ_{g ∘ f}`. -/
theorem rightUnitor_comp (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.hcomp (B.id₂ g) (B.rightUnitorHom f)) (B.assocHom g f (B.id₁ a)) =
      B.rightUnitorHom (B.comp₁ g f) := by
  have hp := B.pentagon g f (B.id₁ a) (B.id₁ a)
  have hstep := congrArg (B.vcomp (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ f) (B.leftUnitorHom (B.id₁ a))))) hp
  rw [← B.vcomp_assoc, B.interchange, B.id_vcomp, B.triangle f (B.id₁ a)] at hstep
  have hnat1 := B.assoc_natural (B.id₂ g) (B.id₂ f) (B.leftUnitorHom (B.id₁ a))
  rw [B.hcomp_id] at hnat1
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ f) (B.leftUnitorHom (B.id₁ a)))),
      hnat1, B.vcomp_assoc, B.triangle (B.comp₁ g f) (B.id₁ a)] at hstep
  have hnat2 := B.assoc_natural (B.id₂ g) (B.rightUnitorHom f) (B.id₂ (B.id₁ a))
  rw [← B.vcomp_assoc, hnat2, B.vcomp_assoc, B.interchange, B.id_vcomp] at hstep
  have hstep2 := congrArg (B.vcomp (B.assocInv g f (B.id₁ a))) hstep
  rw [← B.vcomp_assoc, B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc, B.assoc_inv_hom, B.id_vcomp] at hstep2
  exact B.cancel_whiskerR_id hstep2

/-- `ρ⁻¹_{g ∘ f} = α⁻¹_{g, f, id} ∘ (id_g ⋆ ρ⁻¹_f)`. -/
theorem rightUnitorInv_comp (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.rightUnitorInv (B.comp₁ g f) =
      B.vcomp (B.assocInv g f (B.id₁ a)) (B.hcomp (B.id₂ g) (B.rightUnitorInv f)) := by
  have h1 := B.rightUnitor_comp g f
  have h2 := congrArg (fun z => B.vcomp (B.vcomp (B.assocInv g f (B.id₁ a))
      (B.hcomp (B.id₂ g) (B.rightUnitorInv f))) (B.vcomp z (B.rightUnitorInv (B.comp₁ g f)))) h1
  rw [B.rightUnitor_hom_inv, B.vcomp_id] at h2
  rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ g) (B.rightUnitorInv f)),
      B.interchange, B.id_vcomp, B.rightUnitor_inv_hom, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.assocInv g f _), B.assoc_inv_hom, B.id_vcomp] at h2
  exact h2

/-- Kelly's lemma 3: `λ_{id_a} = ρ_{id_a}`. -/
theorem leftUnitor_id_eq_rightUnitor_id (B : Bicategory) (a : B.Obj) :
    B.leftUnitorHom (B.id₁ a) = B.rightUnitorHom (B.id₁ a) := by
  let i := B.id₁ a
  have hR : B.rightUnitorHom (B.comp₁ i i) = B.hcomp (B.rightUnitorHom i) (B.id₂ i) := by
    have hn := B.rightUnitor_natural (B.rightUnitorHom i)
    have hc := congrArg (B.vcomp (B.rightUnitorInv i)) hn
    rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.rightUnitor_inv_hom, B.id_vcomp, B.id_vcomp] at hc
    exact hc
  have hB := B.rightUnitor_comp i i
  have htri := B.triangle i i
  have hC : B.vcomp (B.hcomp (B.id₂ i) (B.leftUnitorHom i)) (B.assocHom i i i) =
            B.vcomp (B.hcomp (B.id₂ i) (B.rightUnitorHom i)) (B.assocHom i i i) :=
    htri.trans (hR.symm.trans hB.symm)
  have hD := congrArg (fun z => B.vcomp z (B.assocInv i i i)) hC
  rw [B.vcomp_assoc, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id, B.vcomp_id] at hD
  exact B.cancel_whiskerL_id hD

/-- `λ⁻¹_{id_a} = ρ⁻¹_{id_a}`. -/
theorem leftUnitorInv_id_eq_rightUnitorInv_id (B : Bicategory) (a : B.Obj) :
    B.leftUnitorInv (B.id₁ a) = B.rightUnitorInv (B.id₁ a) := by
  have h1 := B.leftUnitor_inv_hom (B.id₁ a)
  rw [B.leftUnitor_id_eq_rightUnitor_id a] at h1
  have h2 := congrArg (fun z => B.vcomp z (B.rightUnitorInv (B.id₁ a))) h1
  rw [B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id, B.id_vcomp] at h2
  exact h2

/-- Inverse Mac Lane Pentagon:
`α⁻¹_{k,h,g∘f} ∘ (id_k ⋆ α⁻¹_{h,g,f}) = α_{k∘h, g, f} ∘ ...` in inverse form:
`((α⁻¹_{k,h,g} ⋆ id_f) ∘ α⁻¹_{k, h∘g, f}) ∘ (id_k ⋆ α⁻¹_{h,g,f}) = α⁻¹_{k∘h, g, f} ∘ α⁻¹_{k, h, g∘f}`. -/
theorem pentagon_inv (B : Bicategory) {a b c d e : B.Obj}
    (k : B.Hom d e) (h : B.Hom c d) (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.hcomp (B.assocInv k h g) (B.id₂ f))
      (B.vcomp (B.assocInv k (B.comp₁ h g) f)
        (B.hcomp (B.id₂ k) (B.assocInv h g f))) =
    B.vcomp (B.assocInv (B.comp₁ k h) g f) (B.assocInv k h (B.comp₁ g f)) := by
  have hp := B.pentagon k h g f
  have h1 := congrArg (fun z =>
    B.vcomp (B.vcomp (B.hcomp (B.assocInv k h g) (B.id₂ f))
      (B.vcomp (B.assocInv k (B.comp₁ h g) f) (B.hcomp (B.id₂ k) (B.assocInv h g f))))
      (B.vcomp z (B.vcomp (B.assocInv (B.comp₁ k h) g f) (B.assocInv k h (B.comp₁ g f))))) hp
  -- Simplify LHS of h1 to `B.vcomp (B.assocInv (B.comp₁ k h) g f) (B.assocInv k h (B.comp₁ g f))`
  -- and RHS of h1 to `B.vcomp (B.hcomp (B.assocInv k h g) (B.id₂ f)) ...`
  simp only [B.vcomp_assoc] at h1
  -- On RHS of h1, `assocHom (k∘h) g f` cancels `assocInv (k∘h) g f`, then `assocHom k h (g∘f)` cancels `assocInv k h (g∘f)`
  rw [← B.vcomp_assoc (B.assocHom (B.comp₁ k h) g f), B.assoc_hom_inv, B.id_vcomp,
      B.assoc_hom_inv, B.vcomp_id] at h1
  -- On LHS of h1, cancel inner pairs one by one:
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ k) (B.assocInv h g f)),
      B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.assocInv k (B.comp₁ h g) f), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.assocInv k h g) (B.id₂ f)),
      B.interchange, B.assoc_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp] at h1
  exact h1.symm

end Bicategory

/-! ## 1. Weak Pseudofunctors -/

/-- A **weak pseudofunctor** `F : B → C` between weak bicategories, with invertible
compositor `mapComp` and unitor `mapId` satisfying naturality, the associativity
hexagon, and left/right unit triangles. -/
structure Pseudofunctor (B C : Bicategory) where
  mapObj : B.Obj → C.Obj
  mapHom : ∀ {a b : B.Obj}, B.Hom a b → C.Hom (mapObj a) (mapObj b)
  mapHom2 : ∀ {a b : B.Obj} {f g : B.Hom a b}, B.Hom2 f g → C.Hom2 (mapHom f) (mapHom g)
  map_id₂ : ∀ {a b : B.Obj} (f : B.Hom a b), mapHom2 (B.id₂ f) = C.id₂ (mapHom f)
  map_vcomp : ∀ {a b : B.Obj} {f g h : B.Hom a b}
    (β : B.Hom2 g h) (α : B.Hom2 f g),
    mapHom2 (B.vcomp β α) = C.vcomp (mapHom2 β) (mapHom2 α)

  -- Invertible compositor φ²_{g,f} : F(g) ∘ F(f) ⇛ F(g ∘ f)
  mapCompHom : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
    C.Hom2 (C.comp₁ (mapHom g) (mapHom f)) (mapHom (B.comp₁ g f))
  mapCompInv : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
    C.Hom2 (mapHom (B.comp₁ g f)) (C.comp₁ (mapHom g) (mapHom f))
  mapComp_inv_hom : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
    C.vcomp (mapCompInv g f) (mapCompHom g f) = C.id₂ (C.comp₁ (mapHom g) (mapHom f))
  mapComp_hom_inv : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
    C.vcomp (mapCompHom g f) (mapCompInv g f) = C.id₂ (mapHom (B.comp₁ g f))
  mapComp_natural : ∀ {a b c : B.Obj}
    {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂),
    C.vcomp (mapHom2 (B.hcomp β α)) (mapCompHom g₁ f₁) =
      C.vcomp (mapCompHom g₂ f₂) (C.hcomp (mapHom2 β) (mapHom2 α))

  -- Invertible unitor φ⁰_a : id_{F a} ⇛ F(id_a)
  mapIdHom : ∀ (a : B.Obj), C.Hom2 (C.id₁ (mapObj a)) (mapHom (B.id₁ a))
  mapIdInv : ∀ (a : B.Obj), C.Hom2 (mapHom (B.id₁ a)) (C.id₁ (mapObj a))
  mapId_inv_hom : ∀ (a : B.Obj), C.vcomp (mapIdInv a) (mapIdHom a) = C.id₂ (C.id₁ (mapObj a))
  mapId_hom_inv : ∀ (a : B.Obj), C.vcomp (mapIdHom a) (mapIdInv a) = C.id₂ (mapHom (B.id₁ a))

  /-- Associativity hexagon for `mapCompHom`. -/
  map_assoc : ∀ {a b c d : B.Obj}
    (h : B.Hom c d) (g : B.Hom b c) (f : B.Hom a b),
    C.vcomp (mapHom2 (B.assocHom h g f))
      (C.vcomp (mapCompHom (B.comp₁ h g) f)
        (C.hcomp (mapCompHom h g) (C.id₂ (mapHom f)))) =
    C.vcomp (mapCompHom h (B.comp₁ g f))
      (C.vcomp (C.hcomp (C.id₂ (mapHom h)) (mapCompHom g f))
        (C.assocHom (mapHom h) (mapHom g) (mapHom f)))

  /-- Left unit triangle for `mapIdHom` and `mapCompHom`. -/
  map_leftUnitor : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.vcomp (mapHom2 (B.leftUnitorHom f))
      (C.vcomp (mapCompHom (B.id₁ b) f)
        (C.hcomp (mapIdHom b) (C.id₂ (mapHom f)))) =
    C.leftUnitorHom (mapHom f)

  /-- Right unit triangle for `mapIdHom` and `mapCompHom`. -/
  map_rightUnitor : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.vcomp (mapHom2 (B.rightUnitorHom f))
      (C.vcomp (mapCompHom f (B.id₁ a))
        (C.hcomp (C.id₂ (mapHom f)) (mapIdHom a))) =
    C.rightUnitorHom (mapHom f)

namespace Pseudofunctor

/-- Naturality of `mapCompInv`. -/
theorem mapCompInv_natural {B C : Bicategory} (F : Pseudofunctor B C)
    {a b c : B.Obj} {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂) :
    C.vcomp (C.hcomp (F.mapHom2 β) (F.mapHom2 α)) (F.mapCompInv g₁ f₁) =
      C.vcomp (F.mapCompInv g₂ f₂) (F.mapHom2 (B.hcomp β α)) := by
  have h0 := F.mapComp_natural β α
  have h1 := congrArg (C.vcomp (F.mapCompInv g₂ f₂)) h0
  rw [← C.vcomp_assoc (F.mapCompInv g₂ f₂) (F.mapCompHom g₂ f₂), F.mapComp_inv_hom, C.id_vcomp] at h1
  have h2 := congrArg (fun z => C.vcomp z (F.mapCompInv g₁ f₁)) h1
  rw [C.vcomp_assoc, C.vcomp_assoc, F.mapComp_hom_inv, C.vcomp_id] at h2
  exact h2.symm

/-- Identity pseudofunctor `Id_B : B → B`. -/
abbrev id (B : Bicategory) : Pseudofunctor B B where
  mapObj a := a
  mapHom f := f
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom g f := B.id₂ (B.comp₁ g f)
  mapCompInv g f := B.id₂ (B.comp₁ g f)
  mapComp_inv_hom g f := B.id_vcomp _
  mapComp_hom_inv g f := B.id_vcomp _
  mapComp_natural β α := by rw [B.vcomp_id, B.id_vcomp]
  mapIdHom a := B.id₂ (B.id₁ a)
  mapIdInv a := B.id₂ (B.id₁ a)
  mapId_inv_hom a := B.id_vcomp _
  mapId_hom_inv a := B.id_vcomp _
  map_assoc h g f := by
    rw [B.hcomp_id, B.id_vcomp, B.vcomp_id, B.hcomp_id, B.id_vcomp, B.id_vcomp]
  map_leftUnitor f := by
    rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]
  map_rightUnitor f := by
    rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]

/-- Cartesian product of two pseudofunctors `F₁ × F₂ : B₁ × B₂ → C₁ × C₂`. -/
abbrev prod {B₁ B₂ C₁ C₂ : Bicategory}
    (F₁ : Pseudofunctor B₁ C₁) (F₂ : Pseudofunctor B₂ C₂) :
    Pseudofunctor (B₁.prod B₂) (C₁.prod C₂) where
  mapObj x := (F₁.mapObj x.1, F₂.mapObj x.2)
  mapHom f := (F₁.mapHom f.1, F₂.mapHom f.2)
  mapHom2 α := (F₁.mapHom2 α.1, F₂.mapHom2 α.2)
  map_id₂ f := Prod.ext (F₁.map_id₂ f.1) (F₂.map_id₂ f.2)
  map_vcomp β α := Prod.ext (F₁.map_vcomp β.1 α.1) (F₂.map_vcomp β.2 α.2)
  mapCompHom g f := (F₁.mapCompHom g.1 f.1, F₂.mapCompHom g.2 f.2)
  mapCompInv g f := (F₁.mapCompInv g.1 f.1, F₂.mapCompInv g.2 f.2)
  mapComp_inv_hom g f := Prod.ext (F₁.mapComp_inv_hom g.1 f.1) (F₂.mapComp_inv_hom g.2 f.2)
  mapComp_hom_inv g f := Prod.ext (F₁.mapComp_hom_inv g.1 f.1) (F₂.mapComp_hom_inv g.2 f.2)
  mapComp_natural β α := Prod.ext (F₁.mapComp_natural β.1 α.1) (F₂.mapComp_natural β.2 α.2)
  mapIdHom a := (F₁.mapIdHom a.1, F₂.mapIdHom a.2)
  mapIdInv a := (F₁.mapIdInv a.1, F₂.mapIdInv a.2)
  mapId_inv_hom a := Prod.ext (F₁.mapId_inv_hom a.1) (F₂.mapId_inv_hom a.2)
  mapId_hom_inv a := Prod.ext (F₁.mapId_hom_inv a.1) (F₂.mapId_hom_inv a.2)
  map_assoc h g f := Prod.ext (F₁.map_assoc h.1 g.1 f.1) (F₂.map_assoc h.2 g.2 f.2)
  map_leftUnitor f := Prod.ext (F₁.map_leftUnitor f.1) (F₂.map_leftUnitor f.2)
  map_rightUnitor f := Prod.ext (F₁.map_rightUnitor f.1) (F₂.map_rightUnitor f.2)

/-- Strict associativity pseudofunctor `((B₁ × B₂) × B₃) → (B₁ × (B₂ × B₃))`. -/
abbrev prodAssoc (B₁ B₂ B₃ : Bicategory) :
    Pseudofunctor ((B₁.prod B₂).prod B₃) (B₁.prod (B₂.prod B₃)) where
  mapObj x := (x.1.1, (x.1.2, x.2))
  mapHom f := (f.1.1, (f.1.2, f.2))
  mapHom2 α := (α.1.1, (α.1.2, α.2))
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := (B₁.id₂ _, (B₂.id₂ _, B₃.id₂ _))
  mapCompInv _ _ := (B₁.id₂ _, (B₂.id₂ _, B₃.id₂ _))
  mapComp_inv_hom _ _ := Prod.ext (B₁.id_vcomp _) (Prod.ext (B₂.id_vcomp _) (B₃.id_vcomp _))
  mapComp_hom_inv _ _ := Prod.ext (B₁.id_vcomp _) (Prod.ext (B₂.id_vcomp _) (B₃.id_vcomp _))
  mapComp_natural _ _ :=
    Prod.ext (by dsimp only [Bicategory.prod]; rw [B₁.vcomp_id, B₁.id_vcomp])
      (Prod.ext (by dsimp only [Bicategory.prod]; rw [B₂.vcomp_id, B₂.id_vcomp])
                (by dsimp only [Bicategory.prod]; rw [B₃.vcomp_id, B₃.id_vcomp]))
  mapIdHom _ := (B₁.id₂ _, (B₂.id₂ _, B₃.id₂ _))
  mapIdInv _ := (B₁.id₂ _, (B₂.id₂ _, B₃.id₂ _))
  mapId_inv_hom _ := Prod.ext (B₁.id_vcomp _) (Prod.ext (B₂.id_vcomp _) (B₃.id_vcomp _))
  mapId_hom_inv _ := Prod.ext (B₁.id_vcomp _) (Prod.ext (B₂.id_vcomp _) (B₃.id_vcomp _))
  map_assoc _ _ _ :=
    Prod.ext (by dsimp only [Bicategory.prod]; rw [B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id, B₁.hcomp_id, B₁.id_vcomp, B₁.id_vcomp])
      (Prod.ext
        (by dsimp only [Bicategory.prod]; rw [B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id, B₂.hcomp_id, B₂.id_vcomp, B₂.id_vcomp])
        (by dsimp only [Bicategory.prod]; rw [B₃.hcomp_id, B₃.id_vcomp, B₃.vcomp_id, B₃.hcomp_id, B₃.id_vcomp, B₃.id_vcomp]))
  map_leftUnitor _ :=
    Prod.ext (by dsimp only [Bicategory.prod]; rw [B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id])
      (Prod.ext (by dsimp only [Bicategory.prod]; rw [B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id])
        (by dsimp only [Bicategory.prod]; rw [B₃.hcomp_id, B₃.id_vcomp, B₃.vcomp_id]))
  map_rightUnitor _ :=
    Prod.ext (by dsimp only [Bicategory.prod]; rw [B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id])
      (Prod.ext (by dsimp only [Bicategory.prod]; rw [B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id])
        (by dsimp only [Bicategory.prod]; rw [B₃.hcomp_id, B₃.id_vcomp, B₃.vcomp_id]))

/-- Left terminal insertion `B → 𝟏 × B`. -/
abbrev leftUnitInsert (B : Bicategory) : Pseudofunctor B (Bicategory.terminal.prod B) where
  mapObj a := ((), a)
  mapHom f := ((), f)
  mapHom2 α := ((), α)
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := ((), B.id₂ _)
  mapCompInv _ _ := ((), B.id₂ _)
  mapComp_inv_hom _ _ := Prod.ext rfl (B.id_vcomp _)
  mapComp_hom_inv _ _ := Prod.ext rfl (B.id_vcomp _)
  mapComp_natural _ _ := Prod.ext rfl (by dsimp only [Bicategory.prod]; rw [B.vcomp_id, B.id_vcomp])
  mapIdHom _ := ((), B.id₂ _)
  mapIdInv _ := ((), B.id₂ _)
  mapId_inv_hom _ := Prod.ext rfl (B.id_vcomp _)
  mapId_hom_inv _ := Prod.ext rfl (B.id_vcomp _)
  map_assoc _ _ _ :=
    Prod.ext rfl (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id, B.hcomp_id, B.id_vcomp, B.id_vcomp])
  map_leftUnitor _ := Prod.ext rfl (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id])
  map_rightUnitor _ := Prod.ext rfl (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id])

/-- Right terminal insertion `B → B × 𝟏`. -/
abbrev rightUnitInsert (B : Bicategory) : Pseudofunctor B (B.prod Bicategory.terminal) where
  mapObj a := (a, ())
  mapHom f := (f, ())
  mapHom2 α := (α, ())
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom _ _ := (B.id₂ _, ())
  mapCompInv _ _ := (B.id₂ _, ())
  mapComp_inv_hom _ _ := Prod.ext (B.id_vcomp _) rfl
  mapComp_hom_inv _ _ := Prod.ext (B.id_vcomp _) rfl
  mapComp_natural _ _ := Prod.ext (by dsimp only [Bicategory.prod]; rw [B.vcomp_id, B.id_vcomp]) rfl
  mapIdHom _ := (B.id₂ _, ())
  mapIdInv _ := (B.id₂ _, ())
  mapId_inv_hom _ := Prod.ext (B.id_vcomp _) rfl
  mapId_hom_inv _ := Prod.ext (B.id_vcomp _) rfl
  map_assoc _ _ _ :=
    Prod.ext (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id, B.hcomp_id, B.id_vcomp, B.id_vcomp]) rfl
  map_leftUnitor _ := Prod.ext (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]) rfl
  map_rightUnitor _ := Prod.ext (by dsimp only [Bicategory.prod]; rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]) rfl

/-- Composition of two pseudofunctors `G ∘ F : B → D`. -/
abbrev comp {B C D : Bicategory} (G : Pseudofunctor C D) (F : Pseudofunctor B C) :
    Pseudofunctor B D where
  mapObj a := G.mapObj (F.mapObj a)
  mapHom f := G.mapHom (F.mapHom f)
  mapHom2 α := G.mapHom2 (F.mapHom2 α)
  map_id₂ f := by rw [F.map_id₂, G.map_id₂]
  map_vcomp β α := by rw [F.map_vcomp, G.map_vcomp]
  mapCompHom g f := D.vcomp (G.mapHom2 (F.mapCompHom g f)) (G.mapCompHom (F.mapHom g) (F.mapHom f))
  mapCompInv g f := D.vcomp (G.mapCompInv (F.mapHom g) (F.mapHom f)) (G.mapHom2 (F.mapCompInv g f))
  mapComp_inv_hom g f := by
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapHom2 (F.mapCompInv g f)),
        ← G.map_vcomp, F.mapComp_inv_hom, G.map_id₂, D.id_vcomp, G.mapComp_inv_hom]
  mapComp_hom_inv g f := by
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapCompHom _ _),
        G.mapComp_hom_inv, D.id_vcomp, ← G.map_vcomp, F.mapComp_hom_inv, G.map_id₂]
  mapComp_natural β α := by
    rw [← D.vcomp_assoc, ← G.map_vcomp, F.mapComp_natural, G.map_vcomp,
        D.vcomp_assoc, G.mapComp_natural, ← D.vcomp_assoc]
  mapIdHom a := D.vcomp (G.mapHom2 (F.mapIdHom a)) (G.mapIdHom (F.mapObj a))
  mapIdInv a := D.vcomp (G.mapIdInv (F.mapObj a)) (G.mapHom2 (F.mapIdInv a))
  mapId_inv_hom a := by
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapHom2 (F.mapIdInv a)),
        ← G.map_vcomp, F.mapId_inv_hom, G.map_id₂, D.id_vcomp, G.mapId_inv_hom]
  mapId_hom_inv a := by
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapIdHom _),
        G.mapId_hom_inv, D.id_vcomp, ← G.map_vcomp, F.mapId_hom_inv, G.map_id₂]
  map_assoc h g f := by
    have hL1 : D.hcomp (D.vcomp (G.mapHom2 (F.mapCompHom h g)) (G.mapCompHom (F.mapHom h) (F.mapHom g)))
        (D.id₂ (G.mapHom (F.mapHom f))) =
      D.vcomp (D.hcomp (G.mapHom2 (F.mapCompHom h g)) (D.id₂ (G.mapHom (F.mapHom f))))
        (D.hcomp (G.mapCompHom (F.mapHom h) (F.mapHom g)) (D.id₂ (G.mapHom (F.mapHom f)))) := by
      rw [D.interchange, D.id_vcomp]
    have hR1 : D.hcomp (D.id₂ (G.mapHom (F.mapHom h)))
        (D.vcomp (G.mapHom2 (F.mapCompHom g f)) (G.mapCompHom (F.mapHom g) (F.mapHom f))) =
      D.vcomp (D.hcomp (D.id₂ (G.mapHom (F.mapHom h))) (G.mapHom2 (F.mapCompHom g f)))
        (D.hcomp (D.id₂ (G.mapHom (F.mapHom h))) (G.mapCompHom (F.mapHom g) (F.mapHom f))) := by
      rw [D.interchange, D.id_vcomp]
    rw [hL1, hR1]
    have hnatL := G.mapComp_natural (F.mapCompHom h g) (C.id₂ (F.mapHom f))
    rw [G.map_id₂] at hnatL
    have hnatR := G.mapComp_natural (C.id₂ (F.mapHom h)) (F.mapCompHom g f)
    rw [G.map_id₂] at hnatR
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapCompHom (F.mapHom (B.comp₁ h g)) (F.mapHom f)),
        ← hnatL]
    simp only [← D.vcomp_assoc]
    rw [← G.map_vcomp, ← G.map_vcomp, C.vcomp_assoc, F.map_assoc, ← C.vcomp_assoc,
        G.map_vcomp, G.map_vcomp]
    simp only [D.vcomp_assoc]
    rw [G.map_assoc]
    rw [← D.vcomp_assoc (G.mapHom2 (C.hcomp _ _)), hnatR]
    simp only [D.vcomp_assoc]
  map_leftUnitor f := by
    have h1 : D.hcomp (D.vcomp (G.mapHom2 (F.mapIdHom _)) (G.mapIdHom (F.mapObj _)))
        (D.id₂ (G.mapHom (F.mapHom f))) =
      D.vcomp (D.hcomp (G.mapHom2 (F.mapIdHom _)) (D.id₂ (G.mapHom (F.mapHom f))))
        (D.hcomp (G.mapIdHom (F.mapObj _)) (D.id₂ (G.mapHom (F.mapHom f)))) := by
      rw [D.interchange, D.id_vcomp]
    rw [h1]
    have hnat := G.mapComp_natural (F.mapIdHom _) (C.id₂ (F.mapHom f))
    rw [G.map_id₂] at hnat
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapCompHom _ _), ← hnat]
    simp only [← D.vcomp_assoc]
    rw [← G.map_vcomp, ← G.map_vcomp, C.vcomp_assoc, F.map_leftUnitor]
    simp only [D.vcomp_assoc]
    exact G.map_leftUnitor (F.mapHom f)
  map_rightUnitor f := by
    have h1 : D.hcomp (D.id₂ (G.mapHom (F.mapHom f)))
        (D.vcomp (G.mapHom2 (F.mapIdHom _)) (G.mapIdHom (F.mapObj _))) =
      D.vcomp (D.hcomp (D.id₂ (G.mapHom (F.mapHom f))) (G.mapHom2 (F.mapIdHom _)))
        (D.hcomp (D.id₂ (G.mapHom (F.mapHom f))) (G.mapIdHom (F.mapObj _))) := by
      rw [D.interchange, D.id_vcomp]
    rw [h1]
    have hnat := G.mapComp_natural (C.id₂ (F.mapHom f)) (F.mapIdHom _)
    rw [G.map_id₂] at hnat
    rw [D.vcomp_assoc, ← D.vcomp_assoc (G.mapCompHom _ _), ← hnat]
    simp only [← D.vcomp_assoc]
    rw [← G.map_vcomp, ← G.map_vcomp, C.vcomp_assoc, F.map_rightUnitor]
    simp only [D.vcomp_assoc]
    exact G.map_rightUnitor (F.mapHom f)

end Pseudofunctor

/-! ## 2. Pseudonatural Transformations -/

/-- A **pseudonatural transformation** `θ : F ⇒ G` between pseudofunctors `F, G : B → C`. -/
structure PseudonaturalTrans {B C : Bicategory} (F G : Pseudofunctor B C) where
  app : ∀ (a : B.Obj), C.Hom (F.mapObj a) (G.mapObj a)
  natHom : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.Hom2 (C.comp₁ (app b) (F.mapHom f)) (C.comp₁ (G.mapHom f) (app a))
  natInv : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.Hom2 (C.comp₁ (G.mapHom f) (app a)) (C.comp₁ (app b) (F.mapHom f))
  nat_inv_hom : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.vcomp (natInv f) (natHom f) = C.id₂ (C.comp₁ (app b) (F.mapHom f))
  nat_hom_inv : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.vcomp (natHom f) (natInv f) = C.id₂ (C.comp₁ (G.mapHom f) (app a))
  nat_naturality : ∀ {a b : B.Obj} {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂),
    C.vcomp (C.hcomp (G.mapHom2 α) (C.id₂ (app a))) (natHom f₁) =
      C.vcomp (natHom f₂) (C.hcomp (C.id₂ (app b)) (F.mapHom2 α))
  /-- Unit coherence of `θ`. -/
  nat_id : ∀ (a : B.Obj),
    C.vcomp (C.hcomp (G.mapIdHom a) (C.id₂ (app a)))
      (C.vcomp (C.leftUnitorInv (app a)) (C.rightUnitorHom (app a))) =
    C.vcomp (natHom (B.id₁ a)) (C.hcomp (C.id₂ (app a)) (F.mapIdHom a))
  /-- Composition coherence (7-gon) of `θ`. -/
  nat_comp : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
    C.vcomp (natHom (B.comp₁ g f)) (C.hcomp (C.id₂ (app c)) (F.mapCompHom g f)) =
    C.vcomp (C.hcomp (G.mapCompHom g f) (C.id₂ (app a)))
      (C.vcomp (C.assocInv (G.mapHom g) (G.mapHom f) (app a))
        (C.vcomp (C.hcomp (C.id₂ (G.mapHom g)) (natHom f))
          (C.vcomp (C.assocHom (G.mapHom g) (app b) (F.mapHom f))
            (C.vcomp (C.hcomp (natHom g) (C.id₂ (F.mapHom f)))
              (C.assocInv (app c) (F.mapHom g) (F.mapHom f))))))

namespace PseudonaturalTrans

/-- Identity pseudonatural transformation `Id_F : F ⇒ F`. -/
def id {B C : Bicategory} (F : Pseudofunctor B C) : PseudonaturalTrans F F where
  app a := C.id₁ (F.mapObj a)
  natHom f := C.vcomp (C.rightUnitorInv (F.mapHom f)) (C.leftUnitorHom (F.mapHom f))
  natInv f := C.vcomp (C.leftUnitorInv (F.mapHom f)) (C.rightUnitorHom (F.mapHom f))
  nat_inv_hom f := by
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv,
        C.id_vcomp, C.leftUnitor_inv_hom]
  nat_hom_inv f := by
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.leftUnitorHom _), C.leftUnitor_hom_inv,
        C.id_vcomp, C.rightUnitor_inv_hom]
  nat_naturality α := by
    rw [← C.vcomp_assoc, C.rightUnitorInv_natural, C.vcomp_assoc, C.leftUnitor_natural,
        ← C.vcomp_assoc]
  nat_id a := by
    have h1 := C.rightUnitorInv_natural (F.mapIdHom a)
    have h2 := C.leftUnitor_natural (F.mapIdHom a)
    rw [C.vcomp_assoc, ← h2, ← C.vcomp_assoc (C.rightUnitorInv _), ← h1, C.vcomp_assoc]
    rw [C.leftUnitor_id_eq_rightUnitor_id, C.leftUnitorInv_id_eq_rightUnitorInv_id]
  nat_comp := by
    intro a b c g f
    have hL1 := C.leftUnitor_natural (F.mapCompHom g f)
    have hL2 := C.rightUnitorInv_natural (F.mapCompHom g f)
    rw [C.vcomp_assoc, ← hL1, ← C.vcomp_assoc, ← hL2]
    let Fg := F.mapHom g
    let Ff := F.mapHom f
    have hf1 : C.hcomp (C.id₂ Fg) (C.vcomp (C.rightUnitorInv Ff) (C.leftUnitorHom Ff)) =
        C.vcomp (C.hcomp (C.id₂ Fg) (C.rightUnitorInv Ff)) (C.hcomp (C.id₂ Fg) (C.leftUnitorHom Ff)) := by
      rw [C.interchange, C.id_vcomp]
    have hf2 : C.hcomp (C.vcomp (C.rightUnitorInv Fg) (C.leftUnitorHom Fg)) (C.id₂ Ff) =
        C.vcomp (C.hcomp (C.rightUnitorInv Fg) (C.id₂ Ff)) (C.hcomp (C.leftUnitorHom Fg) (C.id₂ Ff)) := by
      rw [C.interchange, C.id_vcomp]
    rw [hf1, hf2]
    have htri_cancel : ∀ {u : C.Hom (F.mapObj a) (F.mapObj c)} (x : C.Hom2 u (C.comp₁ Fg Ff)),
        C.vcomp (C.hcomp (C.id₂ Fg) (C.leftUnitorHom Ff))
          (C.vcomp (C.assocHom Fg (C.id₁ (F.mapObj b)) Ff)
            (C.vcomp (C.hcomp (C.rightUnitorInv Fg) (C.id₂ Ff)) x)) = x := by
      intro u x
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ Fg) (C.leftUnitorHom Ff)),
          C.triangle Fg Ff, ← C.vcomp_assoc, C.interchange, C.rightUnitor_hom_inv,
          C.id_vcomp, C.hcomp_id, C.id_vcomp]
    simp only [C.vcomp_assoc]
    rw [htri_cancel]
    rw [C.leftUnitor_comp Fg Ff, C.rightUnitorInv_comp Fg Ff]
    simp only [C.vcomp_assoc]
    rfl

/-- Right whiskering `θ ▷ H : F ∘ H ⇒ G ∘ H`. -/
def whiskerR {A B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (H : Pseudofunctor A B) :
    PseudonaturalTrans (F.comp H) (G.comp H) where
  app a := θ.app (H.mapObj a)
  natHom f := θ.natHom (H.mapHom f)
  natInv f := θ.natInv (H.mapHom f)
  nat_inv_hom f := θ.nat_inv_hom (H.mapHom f)
  nat_hom_inv f := θ.nat_hom_inv (H.mapHom f)
  nat_naturality α := θ.nat_naturality (H.mapHom2 α)
  nat_id a := by
    change C.vcomp (C.hcomp (C.vcomp (G.mapHom2 (H.mapIdHom a)) (G.mapIdHom (H.mapObj a))) (C.id₂ (θ.app (H.mapObj a))))
        (C.vcomp (C.leftUnitorInv (θ.app (H.mapObj a))) (C.rightUnitorHom (θ.app (H.mapObj a)))) =
      C.vcomp (θ.natHom (H.mapHom (A.id₁ a)))
        (C.hcomp (C.id₂ (θ.app (H.mapObj a))) (C.vcomp (F.mapHom2 (H.mapIdHom a)) (F.mapIdHom (H.mapObj a))))
    have hL : C.hcomp (C.vcomp (G.mapHom2 (H.mapIdHom a)) (G.mapIdHom (H.mapObj a))) (C.id₂ (θ.app (H.mapObj a))) =
        C.vcomp (C.hcomp (G.mapHom2 (H.mapIdHom a)) (C.id₂ (θ.app (H.mapObj a))))
          (C.hcomp (G.mapIdHom (H.mapObj a)) (C.id₂ (θ.app (H.mapObj a)))) := by
      rw [C.interchange, C.id_vcomp]
    have hR : C.hcomp (C.id₂ (θ.app (H.mapObj a))) (C.vcomp (F.mapHom2 (H.mapIdHom a)) (F.mapIdHom (H.mapObj a))) =
        C.vcomp (C.hcomp (C.id₂ (θ.app (H.mapObj a))) (F.mapHom2 (H.mapIdHom a)))
          (C.hcomp (C.id₂ (θ.app (H.mapObj a))) (F.mapIdHom (H.mapObj a))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hL, hR, C.vcomp_assoc, θ.nat_id (H.mapObj a), ← C.vcomp_assoc,
        θ.nat_naturality (H.mapIdHom a), C.vcomp_assoc]
  nat_comp g f := by
    dsimp only [Pseudofunctor.comp]
    have hL : C.hcomp (C.id₂ (θ.app (H.mapObj _)))
        (C.vcomp (F.mapHom2 (H.mapCompHom g f)) (F.mapCompHom (H.mapHom g) (H.mapHom f))) =
      C.vcomp (C.hcomp (C.id₂ (θ.app (H.mapObj _))) (F.mapHom2 (H.mapCompHom g f)))
        (C.hcomp (C.id₂ (θ.app (H.mapObj _))) (F.mapCompHom (H.mapHom g) (H.mapHom f))) := by
      rw [C.interchange, C.id_vcomp]
    have hR : C.hcomp (C.vcomp (G.mapHom2 (H.mapCompHom g f)) (G.mapCompHom (H.mapHom g) (H.mapHom f)))
        (C.id₂ (θ.app (H.mapObj _))) =
      C.vcomp (C.hcomp (G.mapHom2 (H.mapCompHom g f)) (C.id₂ (θ.app (H.mapObj _))))
        (C.hcomp (G.mapCompHom (H.mapHom g) (H.mapHom f)) (C.id₂ (θ.app (H.mapObj _)))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hL, hR, ← C.vcomp_assoc, ← θ.nat_naturality (H.mapCompHom g f),
        C.vcomp_assoc, θ.nat_comp (H.mapHom g) (H.mapHom f), ← C.vcomp_assoc]

/-- Vertical composition `η • θ : F ⇒ H` of pseudonatural transformations.
Note: we only need `vcomp` on hom-bicategories `Bicategory.ofStrict2Cat` for `GrayToGPS`,
and we prove it here in full generality for arbitrary weak bicategories `B, C`! -/
def vcomp {B C : Bicategory} {F G H : Pseudofunctor B C}
    (η : PseudonaturalTrans G H) (θ : PseudonaturalTrans F G) :
    PseudonaturalTrans F H where
  app a := C.comp₁ (η.app a) (θ.app a)
  natHom f :=
    C.vcomp (C.assocHom (H.mapHom f) (η.app _) (θ.app _))
      (C.vcomp (C.hcomp (η.natHom f) (C.id₂ (θ.app _)))
        (C.vcomp (C.assocInv (η.app _) (G.mapHom f) (θ.app _))
          (C.vcomp (C.hcomp (C.id₂ (η.app _)) (θ.natHom f))
            (C.assocHom (η.app _) (θ.app _) (F.mapHom f)))))
  natInv f :=
    C.vcomp (C.assocInv (η.app _) (θ.app _) (F.mapHom f))
      (C.vcomp (C.hcomp (C.id₂ (η.app _)) (θ.natInv f))
        (C.vcomp (C.assocHom (η.app _) (G.mapHom f) (θ.app _))
          (C.vcomp (C.hcomp (η.natInv f) (C.id₂ (θ.app _)))
            (C.assocInv (H.mapHom f) (η.app _) (θ.app _)))))
  nat_inv_hom f := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocInv (H.mapHom f) _ _), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (η.natInv f) _), C.interchange, η.nat_inv_hom, C.id_vcomp,
        C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom (η.app _) (G.mapHom f) _), C.assoc_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ (η.app _)) (θ.natInv f)), C.interchange, C.id_vcomp,
        θ.nat_inv_hom, C.hcomp_id, C.id_vcomp, C.assoc_inv_hom]
  nat_hom_inv f := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocHom (η.app _) (θ.app _) _), C.assoc_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ (η.app _)) (θ.natHom f)), C.interchange, C.id_vcomp,
        θ.nat_hom_inv, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocInv (η.app _) (G.mapHom f) _), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (η.natHom f) _), C.interchange, η.nat_hom_inv, C.id_vcomp,
        C.hcomp_id, C.id_vcomp, C.assoc_hom_inv]
  nat_naturality α := by
    rw [← C.vcomp_assoc, ← C.hcomp_id (η.app _) (θ.app _),
        C.assoc_natural (H.mapHom2 α) (C.id₂ (η.app _)) (C.id₂ (θ.app _))]
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.hcomp (H.mapHom2 α) _) _),
        C.interchange, C.id_vcomp, η.nat_naturality α, ← C.id_vcomp (C.id₂ (θ.app _)),
        ← C.interchange]
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.hcomp _ (G.mapHom2 α)) _),
        C.assocInv_natural (C.id₂ (η.app _)) (G.mapHom2 α) (C.id₂ (θ.app _))]
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.id₂ (η.app _)) (C.hcomp (G.mapHom2 α) _)),
        C.interchange, C.id_vcomp, θ.nat_naturality α, ← C.id_vcomp (C.id₂ (η.app _)),
        ← C.interchange]
    rw [C.vcomp_assoc, C.assoc_natural (C.id₂ (η.app _)) (C.id₂ (θ.app _)) (F.mapHom2 α), C.hcomp_id]
    simp only [C.vcomp_assoc, C.id_vcomp]
  nat_id a := by
    rw [C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc,
        ← C.hcomp_id (η.app a) (θ.app a),
        ← C.assoc_natural (C.id₂ (η.app a)) (C.id₂ (θ.app a)) (F.mapIdHom a)]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (η.app a)) (θ.natHom _)), C.interchange, C.id_vcomp,
        ← θ.nat_id a]
    have hsplit1 : C.hcomp (C.id₂ (η.app a))
        (C.vcomp (C.hcomp (G.mapIdHom a) (C.id₂ (θ.app a)))
          (C.vcomp (C.leftUnitorInv (θ.app a)) (C.rightUnitorHom (θ.app a)))) =
      C.vcomp (C.hcomp (C.id₂ (η.app a)) (C.hcomp (G.mapIdHom a) (C.id₂ (θ.app a))))
        (C.vcomp (C.hcomp (C.id₂ (η.app a)) (C.leftUnitorInv (θ.app a)))
          (C.hcomp (C.id₂ (η.app a)) (C.rightUnitorHom (θ.app a)))) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.id_vcomp]
    rw [hsplit1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocInv (η.app a) (G.mapHom (B.id₁ a)) (θ.app a)),
        ← C.assocInv_natural (C.id₂ (η.app a)) (G.mapIdHom a) (C.id₂ (θ.app a))]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (η.natHom (B.id₁ a)) (C.id₂ (θ.app a))),
        C.interchange, C.id_vcomp, ← η.nat_id a]
    have hsplit2 : C.hcomp
        (C.vcomp (C.hcomp (H.mapIdHom a) (C.id₂ (η.app a)))
          (C.vcomp (C.leftUnitorInv (η.app a)) (C.rightUnitorHom (η.app a))))
        (C.id₂ (θ.app a)) =
      C.vcomp (C.hcomp (C.hcomp (H.mapIdHom a) (C.id₂ (η.app a))) (C.id₂ (θ.app a)))
        (C.vcomp (C.hcomp (C.leftUnitorInv (η.app a)) (C.id₂ (θ.app a)))
          (C.hcomp (C.rightUnitorHom (η.app a)) (C.id₂ (θ.app a)))) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.id_vcomp]
    rw [hsplit2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocHom (H.mapHom (B.id₁ a)) (η.app a) (θ.app a)),
        ← C.assoc_natural (H.mapIdHom a) (C.id₂ (η.app a)) (C.id₂ (θ.app a)), C.hcomp_id]
    rw [C.vcomp_assoc]
    congr 1
    -- Remaining pure bicategory coherence:
    -- `λ⁻¹_{η∘θ} ∘ ρ_{η∘θ} = α_{id,η,θ} ∘ (λ⁻¹_η ⋆ id) ∘ (ρ_η ⋆ id) ∘ α⁻¹_{η,id,θ} ∘ (id ⋆ λ⁻¹_θ) ∘ (id ⋆ ρ_θ) ∘ α_{η,θ,id}`
    have htri : ∀ {u : C.Hom (F.mapObj a) (H.mapObj a)}
        (x : C.Hom2 u (C.comp₁ (η.app a) (θ.app a))),
        C.vcomp (C.hcomp (C.rightUnitorHom (η.app a)) (C.id₂ (θ.app a)))
          (C.vcomp (C.assocInv (η.app a) (C.id₁ (G.mapObj a)) (θ.app a))
            (C.vcomp (C.hcomp (C.id₂ (η.app a)) (C.leftUnitorInv (θ.app a))) x)) = x := by
      intro u x
      rw [← C.triangle (η.app a) (θ.app a), C.vcomp_assoc,
          ← C.vcomp_assoc (C.assocHom _ _ _), C.assoc_hom_inv, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (η.app a)) (C.leftUnitorHom (θ.app a))),
          C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id, C.id_vcomp]
    rw [htri]
    rw [C.leftUnitorInv_comp (η.app a) (θ.app a), ← C.rightUnitor_comp (η.app a) (θ.app a)]
    simp only [C.vcomp_assoc]
  nat_comp := by
    intro a b c g f
    let ηc := η.app c; let ηb := η.app b; let ηa := η.app a
    let θc := θ.app c; let θb := θ.app b; let θa := θ.app a
    let Fg := F.mapHom g; let Ff := F.mapHom f
    let Gg := G.mapHom g; let Gf := G.mapHom f
    let Hg := H.mapHom g; let Hf := H.mapHom f
    rw [C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc,
        ← C.hcomp_id ηc θc,
        ← C.assoc_natural (C.id₂ ηc) (C.id₂ θc) (F.mapCompHom g f)]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ ηc) (θ.natHom (B.comp₁ g f))),
        C.interchange, C.id_vcomp, θ.nat_comp g f]
    -- Split `id₂ ηc ⋆ (...)` across the 6 vertical composites of `θ.nat_comp`:
    have hsplitθ : ∀ {u v w : C.Hom (F.mapObj a) (G.mapObj c)}
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.id₂ ηc) (C.vcomp x y) =
          C.vcomp (C.hcomp (C.id₂ ηc) x) (C.hcomp (C.id₂ ηc) y) := by
      intro _ _ _ x y; rw [C.interchange, C.id_vcomp]
    rw [hsplitθ, hsplitθ, hsplitθ, hsplitθ, hsplitθ]
    simp only [C.vcomp_assoc]
    -- Push `G.mapCompHom g f` past `assocInv ηc (G(g∘f)) θa`:
    rw [← C.vcomp_assoc (C.assocInv ηc (G.mapHom (B.comp₁ g f)) θa),
        ← C.assocInv_natural (C.id₂ ηc) (G.mapCompHom g f) (C.id₂ θa)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (η.natHom (B.comp₁ g f)) (C.id₂ θa)),
        C.interchange, C.id_vcomp, η.nat_comp g f]
    have hsplitη : ∀ {u v w : C.Hom (G.mapObj a) (H.mapObj c)}
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.vcomp x y) (C.id₂ θa) =
          C.vcomp (C.hcomp x (C.id₂ θa)) (C.hcomp y (C.id₂ θa)) := by
      intro _ _ _ x y; rw [C.interchange, C.id_vcomp]
    rw [hsplitη, hsplitη, hsplitη, hsplitη, hsplitη]
    simp only [C.vcomp_assoc]
    -- Push `H.mapCompHom g f` past `assocHom (H(g∘f)) ηa θa`:
    rw [← C.vcomp_assoc (C.assocHom (H.mapHom (B.comp₁ g f)) ηa θa),
        ← C.assoc_natural (H.mapCompHom g f) (C.id₂ ηa) (C.id₂ θa), C.hcomp_id]
    rw [C.vcomp_assoc]
    -- Cancel `H.mapCompHom g f ⋆ id₂ (ηa ∘ θa)` on both sides!
    congr 1
    -- Now expand RHS `hcomp`s and push `natHom`s to the same positions using `assoc_natural` & `pentagon`:
    -- Helper: split `(x ∘ y) ⋆ id` and `id ⋆ (x ∘ y)`
    have hLsplit : ∀ {p q r : C.Obj} {u v w : C.Hom p q} (k : C.Hom q r)
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.id₂ k) (C.vcomp x y) =
          C.vcomp (C.hcomp (C.id₂ k) x) (C.hcomp (C.id₂ k) y) := by
      intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
    have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.vcomp x y) (C.id₂ k) =
          C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
      intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
    -- Expand the two `natHom` composites on RHS:
    rw [hLsplit Hg, hLsplit Hg, hLsplit Hg, hLsplit Hg,
        hRsplit Ff, hRsplit Ff, hRsplit Ff, hRsplit Ff]
    simp only [C.vcomp_assoc]
    -- Rewrite the top associator pair via `C.pentagon Hg Hf ηa θa`:
    --   `α_{Hg∘Hf, ηa, θa} ∘ (α⁻¹_{Hg, Hf, ηa} ⋆ id_θa) = α⁻¹_{Hg, Hf, ηa∘θa} ∘ (id_Hg ⋆ α_{Hf, ηa, θa}) ∘ α_{Hg, Hf∘ηa, θa}`!
    have hp1 : C.vcomp (C.assocHom (C.comp₁ Hg Hf) ηa θa) (C.hcomp (C.assocInv Hg Hf ηa) (C.id₂ θa)) =
        C.vcomp (C.assocInv Hg Hf (C.comp₁ ηa θa))
          (C.vcomp (C.hcomp (C.id₂ Hg) (C.assocHom Hf ηa θa)) (C.assocHom Hg (C.comp₁ Hf ηa) θa)) := by
      have hp := C.pentagon Hg Hf ηa θa
      have h1 := congrArg (fun z => C.vcomp (C.assocInv Hg Hf (C.comp₁ ηa θa))
        (C.vcomp z (C.hcomp (C.assocInv Hg Hf ηa) (C.id₂ θa)))) hp
      simp only [C.vcomp_assoc] at h1
      rw [← C.vcomp_assoc (C.assocInv Hg Hf (C.comp₁ ηa θa)) (C.assocHom Hg Hf (C.comp₁ ηa θa)),
          C.assoc_inv_hom, C.id_vcomp] at h1
      rw [C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h1
      exact h1.symm
    rw [← C.vcomp_assoc (C.assocHom (C.comp₁ Hg Hf) ηa θa), hp1]
    simp only [C.vcomp_assoc]
    -- Push `assocHom Hg (Hf ∘ ηa) θa` past `(id_Hg ⋆ η.nat f) ⋆ id_θa` using `assoc_natural`:
    rw [← C.vcomp_assoc (C.assocHom Hg (C.comp₁ Hf ηa) θa),
        ← C.assoc_natural (C.id₂ Hg) (η.natHom f) (C.id₂ θa)]
    simp only [C.vcomp_assoc]
    -- Now BOTH sides start with `assocInv Hg Hf (ηa ∘ θa) ∘ (id_Hg ⋆ assocHom Hf ηa θa) ∘ (id_Hg ⋆ (η.nat f ⋆ id_θa))`!
    congr 1
    congr 1
    congr 1
    -- Apply `C.pentagon Hg ηb Gf θa`:
    --   `α_{Hg, ηb∘Gf, θa} ∘ (α_{Hg, ηb, Gf} ⋆ id_θa) = (id_Hg ⋆ α⁻¹_{ηb, Gf, θa}) ∘ α_{Hg, ηb, Gf∘θa} ∘ α_{Hg∘ηb, Gf, θa}`!
    have hp2 : C.vcomp (C.assocHom Hg (C.comp₁ ηb Gf) θa) (C.hcomp (C.assocHom Hg ηb Gf) (C.id₂ θa)) =
        C.vcomp (C.hcomp (C.id₂ Hg) (C.assocInv ηb Gf θa))
          (C.vcomp (C.assocHom Hg ηb (C.comp₁ Gf θa)) (C.assocHom (C.comp₁ Hg ηb) Gf θa)) := by
      have hp := C.pentagon Hg ηb Gf θa
      have h1 := congrArg (C.vcomp (C.hcomp (C.id₂ Hg) (C.assocInv ηb Gf θa))) hp
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.assoc_inv_hom, C.hcomp_id, C.id_vcomp] at h1
      exact h1
    rw [← C.vcomp_assoc (C.assocHom Hg (C.comp₁ ηb Gf) θa), hp2]
    simp only [C.vcomp_assoc]
    -- Cancel `id_Hg ⋆ assocInv ηb Gf θa` on both sides!
    congr 1
    -- Now push `assocHom (Hg ∘ ηb) Gf θa` past `(η.nat g ⋆ id_Gf) ⋆ id_θa` and `(α⁻¹_{ηc, Gg, Gf} ⋆ id_θa)`:
    rw [← C.vcomp_assoc (C.assocHom (C.comp₁ Hg ηb) Gf θa),
        ← C.assoc_natural (η.natHom g) (C.id₂ Gf) (C.id₂ θa), C.hcomp_id]
    simp only [C.vcomp_assoc]
    -- Collapse the 4-factor associator product on LHS via `C.pentagon ηc Gg Gf θa`:
    have hp3 : ∀ {u : C.Hom (F.mapObj a) (H.mapObj c)}
        (x : C.Hom2 u (C.comp₁ ηc (C.comp₁ Gg (C.comp₁ Gf θa)))),
        C.vcomp (C.assocHom (C.comp₁ ηc Gg) Gf θa)
          (C.vcomp (C.hcomp (C.assocInv ηc Gg Gf) (C.id₂ θa))
            (C.vcomp (C.assocInv ηc (C.comp₁ Gg Gf) θa)
              (C.vcomp (C.hcomp (C.id₂ ηc) (C.assocInv Gg Gf θa)) x))) =
        C.vcomp (C.assocInv ηc Gg (C.comp₁ Gf θa)) x := by
      intro u x
      rw [← C.vcomp_assoc (C.assocInv ηc (C.comp₁ Gg Gf) θa),
          ← C.vcomp_assoc (C.hcomp (C.assocInv ηc Gg Gf) (C.id₂ θa)),
          C.pentagon_inv ηc Gg Gf θa]
      simp only [← C.vcomp_assoc]
      rw [C.assoc_hom_inv, C.id_vcomp]
    rw [hp3]
    -- Now LHS has:
    --   `α_{Hg, ηb, Gf∘θa} ∘ (η.nat g ⋆ id_{Gf∘θa}) ∘ α⁻¹_{ηc, Gg, Gf∘θa} ∘ (id_ηc ⋆ (id_Gg ⋆ θ.nat f)) ∘ ...`
    -- Push `id_ηc ⋆ (id_Gg ⋆ θ.nat f)` up past `α⁻¹_{ηc, Gg, Gf∘θa}` and `η.nat g ⋆ id` and `α_{Hg, ηb, Gf∘θa}`!
    rw [← C.vcomp_assoc (C.assocInv ηc Gg (C.comp₁ Gf θa)),
        ← C.assocInv_natural (C.id₂ ηc) (C.id₂ Gg) (θ.natHom f), C.hcomp_id]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (η.natHom g) (C.id₂ (C.comp₁ Gf θa))),
        C.interchange, C.vcomp_id, C.id_vcomp,
        ← C.id_vcomp (η.natHom g), ← C.vcomp_id (θ.natHom f), ← C.interchange]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocHom Hg ηb (C.comp₁ Gf θa)),
        ← C.hcomp_id Hg ηb,
        ← C.assoc_natural (C.id₂ Hg) (C.id₂ ηb) (θ.natHom f)]
    simp only [C.vcomp_assoc, C.vcomp_id]
    -- Cancel `id_Hg ⋆ (id_ηb ⋆ θ.nat f)` on both sides!
    congr 1
    rw [C.hcomp_id Hg ηb, C.id_vcomp]
    have hp_rhs : ∀ {u : C.Hom (F.mapObj a) (H.mapObj c)}
        (x : C.Hom2 u (C.comp₁ (C.comp₁ (C.comp₁ Hg ηb) θb) Ff)),
        C.vcomp (C.hcomp (C.id₂ Hg) (C.assocHom ηb θb Ff))
          (C.vcomp (C.assocHom Hg (C.comp₁ ηb θb) Ff)
            (C.vcomp (C.hcomp (C.assocHom Hg ηb θb) (C.id₂ Ff)) x)) =
        C.vcomp (C.assocHom Hg ηb (C.comp₁ θb Ff))
          (C.vcomp (C.assocHom (C.comp₁ Hg ηb) θb Ff) x) := by
      intro u x
      rw [← C.vcomp_assoc (C.assocHom Hg (C.comp₁ ηb θb) Ff),
          ← C.vcomp_assoc (C.hcomp (C.id₂ Hg) (C.assocHom ηb θb Ff)),
          C.pentagon Hg ηb θb Ff, C.vcomp_assoc]
    rw [hp_rhs]
    -- Cancel `α_{Hg, ηb, θb∘Ff}` on both sides!
    congr 1
    -- On RHS, push `α_{Hg∘ηb, θb, Ff}` past `(η.nat g ⋆ id_θb) ⋆ id_Ff`:
    rw [← C.vcomp_assoc (C.assocHom (C.comp₁ Hg ηb) θb Ff),
        ← C.assoc_natural (η.natHom g) (C.id₂ θb) (C.id₂ Ff), C.hcomp_id]
    simp only [C.vcomp_assoc]
    -- Cancel `η.nat g ⋆ id_{θb ∘ Ff}` on both sides!
    congr 1
    -- On LHS, `α⁻¹_{ηc, Gg, θb∘Ff} ∘ (id_ηc ⋆ α_{Gg, θb, Ff}) = α_{ηc∘Gg, θb, Ff} ∘ (α⁻¹_{ηc, Gg, θb} ⋆ id_Ff) ∘ α⁻¹_{ηc, Gg∘θb, Ff}` (by `pentagon ηc Gg θb Ff`)!
    have hp4 : C.vcomp (C.assocInv ηc Gg (C.comp₁ θb Ff)) (C.hcomp (C.id₂ ηc) (C.assocHom Gg θb Ff)) =
        C.vcomp (C.assocHom (C.comp₁ ηc Gg) θb Ff)
          (C.vcomp (C.hcomp (C.assocInv ηc Gg θb) (C.id₂ Ff)) (C.assocInv ηc (C.comp₁ Gg θb) Ff)) := by
      have hp := C.pentagon ηc Gg θb Ff
      have h2 := congrArg (C.vcomp (C.assocInv ηc Gg (C.comp₁ θb Ff))) hp
      rw [← C.vcomp_assoc (C.assocInv ηc Gg (C.comp₁ θb Ff)) (C.assocHom ηc Gg (C.comp₁ θb Ff)),
          C.assoc_inv_hom, C.id_vcomp] at h2
      have h3 := congrArg (fun z => C.vcomp z (C.vcomp (C.hcomp (C.assocInv ηc Gg θb) (C.id₂ Ff))
        (C.assocInv ηc (C.comp₁ Gg θb) Ff))) h2
      simp only [C.vcomp_assoc] at h3
      rw [← C.vcomp_assoc (C.hcomp (C.assocHom ηc Gg θb) (C.id₂ Ff)),
          C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
          C.assoc_hom_inv, C.vcomp_id] at h3
      exact h3
    rw [← C.vcomp_assoc (C.assocInv ηc Gg (C.comp₁ θb Ff)), hp4]
    simp only [C.vcomp_assoc]
    congr 1
    congr 1
    rw [← C.vcomp_assoc (C.assocInv ηc (C.comp₁ Gg θb) Ff),
        ← C.assocInv_natural (C.id₂ ηc) (θ.natHom g) (C.id₂ Ff)]
    simp only [C.vcomp_assoc]
    congr 1
    have hp5 := C.pentagon_inv ηc θc Fg Ff
    have h5 := congrArg (fun z => C.vcomp (C.hcomp (C.assocHom ηc θc Fg) (C.id₂ Ff))
      (C.vcomp z (C.assocHom ηc θc (C.comp₁ Fg Ff)))) hp5
    simp only [C.vcomp_assoc] at h5
    rw [← C.vcomp_assoc (C.hcomp (C.assocHom ηc θc Fg) (C.id₂ Ff)),
        C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
        C.assoc_inv_hom, C.vcomp_id] at h5
    exact h5

end PseudonaturalTrans

/-! ## 3. Modifications and Invertible Modifications -/

/-- A **modification** `m : θ ⇛ η` between parallel pseudonatural transformations `θ, η : F ⇒ G`. -/
structure Modification {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ η : PseudonaturalTrans F G) where
  app : ∀ (a : B.Obj), C.Hom2 (θ.app a) (η.app a)
  naturality : ∀ {a b : B.Obj} (f : B.Hom a b),
    C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (app a)) (θ.natHom f) =
      C.vcomp (η.natHom f) (C.hcomp (app b) (C.id₂ (F.mapHom f)))

/-- An **invertible modification** `m : θ ≅ η`. -/
structure InvertibleModification {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ η : PseudonaturalTrans F G) where
  hom : Modification θ η
  inv : Modification η θ
  inv_hom : ∀ (a : B.Obj), C.vcomp (inv.app a) (hom.app a) = C.id₂ (θ.app a)
  hom_inv : ∀ (a : B.Obj), C.vcomp (hom.app a) (inv.app a) = C.id₂ (η.app a)

/-! ## 4. Pseudonatural Adjoint Equivalences -/

/-- A **pseudonatural adjoint equivalence** `e : F ≃ G` between pseudofunctors `F, G : B → C`
(Gordon–Power–Street 1995 / Gurski 2013): forward & inverse pseudonatural transformations,
invertible unit `η : Id_F ≅ inv • to` and counit `ε : to • inv ≅ Id_G` modifications,
satisfying the two adjoint triangle identities at every object `a : B.Obj`. -/
structure PseudonaturalAdjointEquiv {B C : Bicategory} (F G : Pseudofunctor B C) where
  toFun : PseudonaturalTrans F G
  invFun : PseudonaturalTrans G F
  unit : InvertibleModification (PseudonaturalTrans.id F) (invFun.vcomp toFun)
  counit : InvertibleModification (toFun.vcomp invFun) (PseudonaturalTrans.id G)
  /-- Left adjoint triangle identity at every `a : B.Obj`:
  `λ_{to a} ∘ (ε_a ⋆ id_{to a}) ∘ α⁻¹_{to a, inv a, to a} ∘ (id_{to a} ⋆ η_a) ∘ ρ⁻¹_{to a} = id₂ (to a)`. -/
  triangle_left : ∀ (a : B.Obj),
    C.vcomp (C.leftUnitorHom (toFun.app a))
      (C.vcomp (C.hcomp (counit.hom.app a) (C.id₂ (toFun.app a)))
        (C.vcomp (C.assocInv (toFun.app a) (invFun.app a) (toFun.app a))
          (C.vcomp (C.hcomp (C.id₂ (toFun.app a)) (unit.hom.app a))
            (C.rightUnitorInv (toFun.app a))))) =
    C.id₂ (toFun.app a)
  /-- Right adjoint triangle identity at every `a : B.Obj`:
  `ρ_{inv a} ∘ (id_{inv a} ⋆ ε_a) ∘ α_{inv a, to a, inv a} ∘ (η_a ⋆ id_{inv a}) ∘ λ⁻¹_{inv a} = id₂ (inv a)`. -/
  triangle_right : ∀ (a : B.Obj),
    C.vcomp (C.rightUnitorHom (invFun.app a))
      (C.vcomp (C.hcomp (C.id₂ (invFun.app a)) (counit.hom.app a))
        (C.vcomp (C.assocHom (invFun.app a) (toFun.app a) (invFun.app a))
          (C.vcomp (C.hcomp (unit.hom.app a) (C.id₂ (invFun.app a)))
            (C.leftUnitorInv (invFun.app a))))) =
    C.id₂ (invFun.app a)

end TriDHTT
