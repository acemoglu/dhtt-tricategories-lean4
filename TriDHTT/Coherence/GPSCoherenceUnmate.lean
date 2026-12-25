import TriDHTT.Coherence.GPSCoherencePre

set_option autoImplicit false

namespace TriDHTT

/-!
# GPS Coherence: `S2AdjEquiv` Unmating Calculus & `yoneda_unit_coh`

Proves the middle-unit 3-dimensional coherence axiom (`trihom_unit_coh`) for
`yonedaTrihomPre T : TrihomomorphismPre T (GrayCategory.toGPSTricategory (st T))`
via pure `Strict2Cat` / `GrayCategory` unmating calculus and pointwise reduction
to `T.ta3_midNorm`.
-/

/-! ## Section 1: `S2AdjEquiv`, Unmating Calculus & Gray `eqToHom₂` Helpers -/

section S2AdjEquivCalculus

theorem s2_eqToHom₂_self {C : Strict2Cat} {x y : C.Obj} {f : C.Hom x y} (h : f = f) :
    C.eqToHom₂ h = C.id₂ f := rfl


/-- An internal adjoint equivalence in a `Strict2Cat`: `S2Equiv` plus the two
triangle identities. -/
structure S2AdjEquiv (C : Strict2Cat) (x y : C.Obj) extends S2Equiv C x y where
  triangle_left :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ to))
      (C.vcomp (C.hcomp ε (C.id₂ to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ to inv to).symm)
          (C.vcomp (C.hcomp (C.id₂ to) η)
            (C.eqToHom₂ (C.comp₁_id to).symm)))) = C.id₂ to
  triangle_right :
    C.vcomp (C.eqToHom₂ (C.comp₁_id inv))
      (C.vcomp (C.hcomp (C.id₂ inv) ε)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ inv to inv))
          (C.vcomp (C.hcomp η (C.id₂ inv))
            (C.eqToHom₂ (C.id_comp₁ inv).symm)))) = C.id₂ inv

/-- Inverse left triangle identity for `S2AdjEquiv`. -/
theorem S2AdjEquiv.triangle_left_inv {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) :
    C.vcomp (C.eqToHom₂ (C.comp₁_id e.to))
      (C.vcomp (C.hcomp (C.id₂ e.to) e.ηInv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e.to e.inv e.to))
          (C.vcomp (C.hcomp e.εInv (C.id₂ e.to))
            (C.eqToHom₂ (C.id_comp₁ e.to).symm)))) = C.id₂ e.to := by
  let lhs :=
    C.vcomp (C.eqToHom₂ (C.comp₁_id e.to))
      (C.vcomp (C.hcomp (C.id₂ e.to) e.ηInv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e.to e.inv e.to))
          (C.vcomp (C.hcomp e.εInv (C.id₂ e.to))
            (C.eqToHom₂ (C.id_comp₁ e.to).symm))))
  have h := congrArg (C.vcomp lhs) e.triangle_left
  rw [C.vcomp_id] at h
  dsimp only [lhs] at h
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ e.to).symm) (C.eqToHom₂ (C.id_comp₁ e.to)),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.hcomp e.εInv (C.id₂ e.to)) (C.hcomp e.ε (C.id₂ e.to)),
      ← s2_hcomp_vcomp_left, e.ε_inv_hom, C.hcomp_id, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e.to e.inv e.to)) (C.eqToHom₂ (C.assoc₁ e.to e.inv e.to).symm),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.to) e.ηInv) (C.hcomp (C.id₂ e.to) e.η),
      ← s2_hcomp_vcomp_right, e.η_inv_hom, C.hcomp_id, C.id_vcomp] at h
  rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self] at h
  exact h.symm

/-- Inverse right triangle identity for `S2AdjEquiv`. -/
theorem S2AdjEquiv.triangle_right_inv {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ e.inv))
      (C.vcomp (C.hcomp e.ηInv (C.id₂ e.inv))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) e.εInv)
            (C.eqToHom₂ (C.comp₁_id e.inv).symm)))) = C.id₂ e.inv := by
  let lhs :=
    C.vcomp (C.eqToHom₂ (C.id_comp₁ e.inv))
      (C.vcomp (C.hcomp e.ηInv (C.id₂ e.inv))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) e.εInv)
            (C.eqToHom₂ (C.comp₁_id e.inv).symm))))
  have h := congrArg (C.vcomp lhs) e.triangle_right
  rw [C.vcomp_id] at h
  dsimp only [lhs] at h
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id e.inv).symm) (C.eqToHom₂ (C.comp₁_id e.inv)),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) e.εInv) (C.hcomp (C.id₂ e.inv) e.ε),
      ← s2_hcomp_vcomp_right, e.ε_inv_hom, C.hcomp_id, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv).symm) (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv)),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at h
  rw [← C.vcomp_assoc (C.hcomp e.ηInv (C.id₂ e.inv)) (C.hcomp e.η (C.id₂ e.inv)),
      ← s2_hcomp_vcomp_left, e.η_inv_hom, C.hcomp_id, C.id_vcomp] at h
  rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self] at h
  exact h.symm

/-- Lift a `PseudonaturalAdjointEquiv` into `Bicategory.ofStrict2Cat C` at `a`. -/
def S2AdjEquiv.ofPsNatAdjEquiv {B : Bicategory} {C : Strict2Cat}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat C)}
    (e : PseudonaturalAdjointEquiv F G) (a : B.Obj) :
    S2AdjEquiv C (F.mapObj a) (G.mapObj a) where
  toS2Equiv := S2Equiv.ofPsNatAdjEquiv e a
  triangle_left := e.triangle_left a
  triangle_right := e.triangle_right a

/-- Rebind `to` and `inv` of an `S2AdjEquiv` along equalities. -/
def S2AdjEquiv.rebind {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) {to' : C.Hom x y} {inv' : C.Hom y x}
    (hto : to' = e.to) (hinv : inv' = e.inv) : S2AdjEquiv C x y where
  toS2Equiv := e.toS2Equiv.rebind hto hinv
  triangle_left := by
    subst hto; subst hinv
    dsimp only [S2Equiv.rebind]
    simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    exact e.triangle_left
  triangle_right := by
    subst hto; subst hinv
    dsimp only [S2Equiv.rebind]
    simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    exact e.triangle_right

/-- Left-whisker an `S2AdjEquiv` in a `GrayCategory`. -/
def S2AdjEquiv.whiskerL_gray {G : GrayCategory} {a b c : G.Obj}
    (k : G.Hom₁ b c) {f g : G.Hom₁ a b}
    (e : S2AdjEquiv (G.hom a b) f g) :
    S2AdjEquiv (G.hom a c) (G.comp₁ k f) (G.comp₁ k g) where
  toS2Equiv := e.toS2Equiv.whiskerL_gray k
  triangle_left := by
    have h := congrArg (G.whiskerL₃ k) e.triangle_left
    rw [G.whiskerL₃_id] at h
    have hWLh : ∀ {x y z : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ y z} {α₁ α₂ : G.Hom₂ x y}
        (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂),
        G.whiskerL₃ k ((G.hom a b).hcomp Ψ Φ) =
          (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₂ α₂).symm)
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ k Ψ) (G.whiskerL₃ k Φ))
              ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₁ α₁))) := by
      intro _ _ _ _ _ _ _ Ψ Φ
      have h0 := G.whiskerL₃_hcomp k Ψ Φ
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, hWLh, G.whiskerL₃_id,
      (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc,
      (G.hom a c).vcomp_eqToHom₂_eq] at h
    dsimp only [S2Equiv.whiskerL_gray, GrayCore.eqToHom₃] at h ⊢
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
    exact h
  triangle_right := by
    have h := congrArg (G.whiskerL₃ k) e.triangle_right
    rw [G.whiskerL₃_id] at h
    have hWLh : ∀ {x y z : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ y z} {α₁ α₂ : G.Hom₂ x y}
        (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂),
        G.whiskerL₃ k ((G.hom a b).hcomp Ψ Φ) =
          (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₂ α₂).symm)
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ k Ψ) (G.whiskerL₃ k Φ))
              ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₁ α₁))) := by
      intro _ _ _ _ _ _ _ Ψ Φ
      have h0 := G.whiskerL₃_hcomp k Ψ Φ
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, hWLh, G.whiskerL₃_id,
      (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc,
      (G.hom a c).vcomp_eqToHom₂_eq] at h
    dsimp only [S2Equiv.whiskerL_gray, GrayCore.eqToHom₃] at h ⊢
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
    exact h

/-- Right-whisker an `S2AdjEquiv` in a `GrayCategory`. -/
def S2AdjEquiv.whiskerR_gray {G : GrayCategory} {a b c : G.Obj}
    {g h : G.Hom₁ b c} (e : S2AdjEquiv (G.hom b c) g h)
    (f : G.Hom₁ a b) :
    S2AdjEquiv (G.hom a c) (G.comp₁ g f) (G.comp₁ h f) where
  toS2Equiv := e.toS2Equiv.whiskerR_gray f
  triangle_left := by
    have h := congrArg (fun x => G.whiskerR₃ x f) e.triangle_left
    rw [G.whiskerR₃_id] at h
    have hWRh : ∀ {x y z : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ y z} {α₁ α₂ : G.Hom₂ x y}
        (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂),
        G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f =
          (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Φ f))
              ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
      intro _ _ _ _ _ _ _ Ψ Φ
      have h0 := G.whiskerR₃_hcomp Ψ Φ f
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, hWRh, G.whiskerR₃_id,
      (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc,
      (G.hom a c).vcomp_eqToHom₂_eq] at h
    dsimp only [S2Equiv.whiskerR_gray, GrayCore.eqToHom₃] at h ⊢
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
    exact h
  triangle_right := by
    have h := congrArg (fun x => G.whiskerR₃ x f) e.triangle_right
    rw [G.whiskerR₃_id] at h
    have hWRh : ∀ {x y z : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ y z} {α₁ α₂ : G.Hom₂ x y}
        (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂),
        G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f =
          (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Φ f))
              ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
      intro _ _ _ _ _ _ _ Ψ Φ
      have h0 := G.whiskerR₃_hcomp Ψ Φ f
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, hWRh, G.whiskerR₃_id,
      (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc,
      (G.hom a c).vcomp_eqToHom₂_eq] at h
    dsimp only [S2Equiv.whiskerR_gray, GrayCore.eqToHom₃] at h ⊢
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
    repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
    exact h

/-- Vertical composition of two `S2AdjEquiv`s in a `Strict2Cat`. -/
def S2AdjEquiv.comp {C : Strict2Cat} {x y z : C.Obj}
    (d : S2AdjEquiv C y z) (e : S2AdjEquiv C x y) : S2AdjEquiv C x z where
  toS2Equiv := d.toS2Equiv.comp e.toS2Equiv
  triangle_left := by
    change C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ d.to e.to)))
      (C.vcomp (C.hcomp (d.toS2Equiv.comp e.toS2Equiv).ε (C.id₂ (C.comp₁ d.to e.to)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d.to e.to) (C.comp₁ e.inv d.inv) (C.comp₁ d.to e.to)).symm)
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d.to e.to)) (d.toS2Equiv.comp e.toS2Equiv).η)
            (C.eqToHom₂ (C.comp₁_id (C.comp₁ d.to e.to)).symm)))) = C.id₂ (C.comp₁ d.to e.to)
    dsimp only [S2Equiv.comp]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    -- Slide `d.η` past `e.ε` using interchange after reassociating
    have h1 :
        C.hcomp (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv))) (C.id₂ (C.comp₁ d.to e.to)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d.to (C.comp₁ (C.id₁ y) d.inv) (C.comp₁ d.to e.to)).symm)
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp (C.hcomp e.ε (C.id₂ d.inv)) (C.id₂ (C.comp₁ d.to e.to))))
            (C.eqToHom₂ (C.assoc₁ d.to (C.comp₁ (C.comp₁ e.to e.inv) d.inv) (C.comp₁ d.to e.to)))) := by
      have h0 := s2_assoc_nat C (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv)) (C.id₂ (C.comp₁ d.to e.to))
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d.to (C.comp₁ (C.id₁ y) d.inv) (C.comp₁ d.to e.to)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h2 :
        C.hcomp (C.hcomp e.ε (C.id₂ d.inv)) (C.id₂ (C.comp₁ d.to e.to)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y) d.inv (C.comp₁ d.to e.to)).symm)
          (C.vcomp (C.hcomp e.ε (C.id₂ (C.comp₁ d.inv (C.comp₁ d.to e.to))))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ e.to e.inv) d.inv (C.comp₁ d.to e.to)))) := by
      have h0 := s2_assoc_nat C e.ε (C.id₂ d.inv) (C.id₂ (C.comp₁ d.to e.to))
      rw [C.hcomp_id d.inv (C.comp₁ d.to e.to)] at h0
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y) d.inv (C.comp₁ d.to e.to)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h3 :
        C.hcomp (C.id₂ (C.comp₁ d.to e.to)) (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv (C.comp₁ (C.comp₁ d.inv d.to) e.to))).symm)
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp (C.id₂ e.to) (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to)))))
            (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv (C.comp₁ (C.id₁ y) e.to))))) := by
      rw [← C.hcomp_id d.to e.to]
      have h0 := s2_assoc_nat C (C.id₂ d.to) (C.id₂ e.to) (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to)))
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv (C.comp₁ (C.comp₁ d.inv d.to) e.to))).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h4 :
        C.hcomp (C.id₂ e.to) (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e.to e.inv (C.comp₁ (C.comp₁ d.inv d.to) e.to)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ e.to e.inv)) (C.hcomp d.η (C.id₂ e.to)))
            (C.eqToHom₂ (C.assoc₁ e.to e.inv (C.comp₁ (C.id₁ y) e.to)).symm)) := by
      rw [← C.hcomp_id e.to e.inv]
      have h0 := s2_assoc_nat C (C.id₂ e.to) (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to))
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ e.to e.inv (C.comp₁ (C.id₁ y) e.to)).symm)) h0
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    have h5 :
        C.hcomp (C.id₂ (C.comp₁ d.to e.to)) e.η =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv e.to)).symm)
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp (C.id₂ e.to) e.η))
            (C.eqToHom₂ (C.assoc₁ d.to e.to (C.id₁ x)))) := by
      rw [← C.hcomp_id d.to e.to]
      have h0 := s2_assoc_nat C (C.id₂ d.to) (C.id₂ e.to) e.η
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv e.to)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h6 :
        C.hcomp e.ε (C.id₂ (C.comp₁ d.inv (C.comp₁ d.to e.to))) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.assoc₁ d.inv d.to e.to)))
          (C.vcomp (C.hcomp e.ε (C.id₂ (C.comp₁ (C.comp₁ d.inv d.to) e.to)))
            (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ e.to e.inv)) (C.assoc₁ d.inv d.to e.to)).symm)) := by
      have h0 := C.hcomp_eqToHom₂_right_comm e.ε (C.assoc₁ d.inv d.to e.to)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ e.to e.inv)) (C.assoc₁ d.inv d.to e.to)).symm)) h0
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    rw [h1, h2, h6, h3, h4, h5]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Now interchange `e.ε` and `d.η * id₂ e.to` inside `C.hcomp (C.id₂ d.to) _`!
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ (C.comp₁ (C.comp₁ d.inv d.to) e.to))))
          (C.hcomp (C.id₂ d.to) (C.hcomp (C.id₂ (C.comp₁ e.to e.inv)) (C.hcomp d.η (C.id₂ e.to)))),
        ← s2_hcomp_vcomp_right,
        s2_interchange_LR C e.ε (C.hcomp d.η (C.id₂ e.to)),
        s2_hcomp_vcomp_right]
    simp only [C.vcomp_assoc]
    -- Collapse `e.ε` with `e.η` via `e.triangle_left`!
    have heL :
        C.vcomp (C.eqToHom₂ (C.id_comp₁ e.to))
          (C.vcomp (C.hcomp e.ε (C.id₂ e.to))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e.to e.inv e.to).symm)
              (C.vcomp (C.hcomp (C.id₂ e.to) e.η) (C.eqToHom₂ (C.comp₁_id e.to).symm)))) =
        C.id₂ e.to := e.triangle_left
    have hStrip :
        C.hcomp e.ε (C.id₂ (C.comp₁ (C.id₁ y) e.to)) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.id_comp₁ e.to)).symm)
          (C.vcomp (C.hcomp e.ε (C.id₂ e.to))
            (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ e.to e.inv)) (C.id_comp₁ e.to)))) := by
      have h0 := C.hcomp_eqToHom₂_right_comm e.ε (C.id_comp₁ e.to)
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.id_comp₁ e.to)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    rw [hStrip]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hE' :
        C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ e.to)))
          (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ d.to) (C.assoc₁ e.to e.inv e.to).symm))
            (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp (C.id₂ e.to) e.η))
              (C.eqToHom₂ (congrArg (C.comp₁ d.to) (C.comp₁_id e.to).symm)))) =
        C.eqToHom₂ (congrArg (C.comp₁ d.to) (C.id_comp₁ e.to).symm) := by
      have htri := congrArg (C.hcomp (C.id₂ d.to))
        (congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ e.to).symm)) heL)
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp, C.vcomp_id] at htri
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at htri
      exact htri
    rw [hE']
    -- Now collapse `d.ε` with `d.η` via `d.triangle_left`!
    simp only [s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hd1 :
        C.hcomp (C.id₂ d.to) (C.hcomp (C.id₂ (C.id₁ y)) (C.hcomp d.η (C.id₂ e.to))) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ d.to) (C.id_comp₁ (C.comp₁ (C.comp₁ d.inv d.to) e.to))).symm)
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp d.η (C.id₂ e.to)))
            (C.eqToHom₂ (congrArg (C.comp₁ d.to) (C.id_comp₁ (C.comp₁ (C.id₁ y) e.to))))) := by
      have h0 := C.id_hcomp (C.hcomp d.η (C.id₂ e.to))
      have h1' := congrArg (C.hcomp (C.id₂ d.to)) (congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ _).symm)) h0)
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left] at h1'
      exact h1'
    have hd2 :
        C.hcomp (C.id₂ d.to) (C.hcomp d.η (C.id₂ e.to)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d.to (C.comp₁ d.inv d.to) e.to))
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ d.to) d.η) (C.id₂ e.to))
            (C.eqToHom₂ (C.assoc₁ d.to (C.id₁ y) e.to).symm)) := by
      have h0 := s2_assoc_nat C (C.id₂ d.to) d.η (C.id₂ e.to)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ d.to (C.id₁ y) e.to).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    have hd3 :
        C.hcomp d.ε (C.id₂ (C.comp₁ d.to e.to)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ z) d.to e.to))
          (C.vcomp (C.hcomp (C.hcomp d.ε (C.id₂ d.to)) (C.id₂ e.to))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ d.to d.inv) d.to e.to).symm)) := by
      rw [← C.hcomp_id d.to e.to]
      have h0 := s2_assoc_nat C d.ε (C.id₂ d.to) (C.id₂ e.to)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ (C.comp₁ d.to d.inv) d.to e.to).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    rw [hd1, hd2, hd3]
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hdL := congrArg (fun z => C.hcomp z (C.id₂ e.to)) d.triangle_left
    rw [C.hcomp_id d.to e.to] at hdL
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hdL
    exact hdL
  triangle_right := by
    change C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ e.inv d.inv)))
      (C.vcomp (C.hcomp (C.id₂ (C.comp₁ e.inv d.inv)) (d.toS2Equiv.comp e.toS2Equiv).ε)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e.inv d.inv) (C.comp₁ d.to e.to) (C.comp₁ e.inv d.inv)))
          (C.vcomp (C.hcomp (d.toS2Equiv.comp e.toS2Equiv).η (C.id₂ (C.comp₁ e.inv d.inv)))
            (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e.inv d.inv)).symm)))) = C.id₂ (C.comp₁ e.inv d.inv)
    dsimp only [S2Equiv.comp]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    have h1 :
        C.hcomp (C.id₂ (C.comp₁ e.inv d.inv)) (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to (C.comp₁ (C.id₁ y) d.inv))).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ d.inv) (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv)))))
            (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to (C.comp₁ (C.comp₁ e.to e.inv) d.inv))))) := by
      rw [← C.hcomp_id e.inv d.inv]
      have h0 := s2_assoc_nat C (C.id₂ e.inv) (C.id₂ d.inv) (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv)))
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to (C.comp₁ (C.id₁ y) d.inv))).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h2 :
        C.hcomp (C.id₂ d.inv) (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d.inv d.to (C.comp₁ (C.id₁ y) d.inv)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d.inv d.to)) (C.hcomp e.ε (C.id₂ d.inv)))
            (C.eqToHom₂ (C.assoc₁ d.inv d.to (C.comp₁ (C.comp₁ e.to e.inv) d.inv)).symm)) := by
      rw [← C.hcomp_id d.inv d.to]
      have h0 := s2_assoc_nat C (C.id₂ d.inv) (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv))
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ d.inv d.to (C.comp₁ (C.comp₁ e.to e.inv) d.inv)).symm)) h0
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    have h3 :
        C.hcomp (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to))) (C.id₂ (C.comp₁ e.inv d.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv (C.comp₁ (C.comp₁ d.inv d.to) e.to) (C.comp₁ e.inv d.inv)).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp (C.hcomp d.η (C.id₂ e.to)) (C.id₂ (C.comp₁ e.inv d.inv))))
            (C.eqToHom₂ (C.assoc₁ e.inv (C.comp₁ (C.id₁ y) e.to) (C.comp₁ e.inv d.inv)))) := by
      have h0 := s2_assoc_nat C (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to)) (C.id₂ (C.comp₁ e.inv d.inv))
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv (C.comp₁ (C.comp₁ d.inv d.to) e.to) (C.comp₁ e.inv d.inv)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h4 :
        C.hcomp (C.hcomp d.η (C.id₂ e.to)) (C.id₂ (C.comp₁ e.inv d.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d.inv d.to) e.to (C.comp₁ e.inv d.inv)).symm)
          (C.vcomp (C.hcomp d.η (C.id₂ (C.comp₁ e.to (C.comp₁ e.inv d.inv))))
            (C.eqToHom₂ (C.assoc₁ (C.id₁ y) e.to (C.comp₁ e.inv d.inv)))) := by
      have h0 := s2_assoc_nat C d.η (C.id₂ e.to) (C.id₂ (C.comp₁ e.inv d.inv))
      rw [C.hcomp_id e.to (C.comp₁ e.inv d.inv)] at h0
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d.inv d.to) e.to (C.comp₁ e.inv d.inv)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    have h5 :
        C.hcomp d.η (C.id₂ (C.comp₁ e.to (C.comp₁ e.inv d.inv))) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d.inv d.to)) (C.assoc₁ e.to e.inv d.inv)))
          (C.vcomp (C.hcomp d.η (C.id₂ (C.comp₁ (C.comp₁ e.to e.inv) d.inv)))
            (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.assoc₁ e.to e.inv d.inv)).symm)) := by
      have h0 := C.hcomp_eqToHom₂_right_comm d.η (C.assoc₁ e.to e.inv d.inv)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.assoc₁ e.to e.inv d.inv)).symm)) h0
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    have h6 :
        C.hcomp (C.id₂ (C.comp₁ e.inv d.inv)) d.ε =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.id₁ z)).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ d.inv) d.ε))
            (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to d.inv)))) := by
      rw [← C.hcomp_id e.inv d.inv]
      have h0 := s2_assoc_nat C (C.id₂ e.inv) (C.id₂ d.inv) d.ε
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.id₁ z)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    rw [h1, h2, h3, h4, h5, h6]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Interchange `e.ε * id₂ d.inv` and `d.η` inside `C.hcomp (C.id₂ e.inv) _`!
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ (C.comp₁ d.inv d.to)) (C.hcomp e.ε (C.id₂ d.inv))))
          (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ (C.comp₁ (C.comp₁ e.to e.inv) d.inv)))),
        ← s2_hcomp_vcomp_right,
        ← s2_interchange_LR C d.η (C.hcomp e.ε (C.id₂ d.inv)),
        s2_hcomp_vcomp_right]
    simp only [C.vcomp_assoc]
    -- Collapse `d.ε` and `d.η` via `d.triangle_right`!
    have hStripD :
        C.hcomp d.η (C.id₂ (C.comp₁ (C.id₁ y) d.inv)) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d.inv d.to)) (C.id_comp₁ d.inv)).symm)
          (C.vcomp (C.hcomp d.η (C.id₂ d.inv))
            (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y)) (C.id_comp₁ d.inv)))) := by
      have h0 := C.hcomp_eqToHom₂_right_comm d.η (C.id_comp₁ d.inv)
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d.inv d.to)) (C.id_comp₁ d.inv)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    rw [hStripD]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hdR := congrArg (C.hcomp (C.id₂ e.inv)) d.triangle_right
    rw [C.hcomp_id e.inv d.inv] at hdR
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left] at hdR
    have hdR' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (congrArg (C.comp₁ e.inv) (C.id_comp₁ d.inv)))) hdR
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id, C.id_vcomp] at hdR'
    rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ d.inv))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ d.inv) d.ε)),
        ← C.vcomp_assoc (C.eqToHom₂ _),
        hdR']
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Collapse `e.ε` and `e.η` via `e.triangle_right`!
    have he1 :
        C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ (C.id₁ y)) (C.hcomp e.ε (C.id₂ d.inv))) =
        C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ e.inv) (C.id_comp₁ (C.comp₁ (C.id₁ y) d.inv))).symm)
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp e.ε (C.id₂ d.inv)))
            (C.eqToHom₂ (congrArg (C.comp₁ e.inv) (C.id_comp₁ (C.comp₁ (C.comp₁ e.to e.inv) d.inv))))) := by
      have h0 := C.id_hcomp (C.hcomp e.ε (C.id₂ d.inv))
      have h1' := congrArg (C.hcomp (C.id₂ e.inv)) (congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ _).symm)) h0)
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left] at h1'
      exact h1'
    have he2 :
        C.hcomp (C.id₂ e.inv) (C.hcomp e.ε (C.id₂ d.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv (C.id₁ y) d.inv))
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ e.inv) e.ε) (C.id₂ d.inv))
            (C.eqToHom₂ (C.assoc₁ e.inv (C.comp₁ e.to e.inv) d.inv).symm)) := by
      have h0 := s2_assoc_nat C (C.id₂ e.inv) e.ε (C.id₂ d.inv)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ e.inv (C.comp₁ e.to e.inv) d.inv).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    have he3 :
        C.hcomp e.η (C.id₂ (C.comp₁ e.inv d.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e.inv e.to) e.inv d.inv))
          (C.vcomp (C.hcomp (C.hcomp e.η (C.id₂ e.inv)) (C.id₂ d.inv))
            (C.eqToHom₂ (C.assoc₁ (C.id₁ x) e.inv d.inv).symm)) := by
      rw [← C.hcomp_id e.inv d.inv]
      have h0 := s2_assoc_nat C e.η (C.id₂ e.inv) (C.id₂ d.inv)
      have h1' := congrArg (fun z => C.vcomp z (C.eqToHom₂ (C.assoc₁ (C.id₁ x) e.inv d.inv).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
      exact h1'.symm
    rw [he1, he2, he3]
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have heR := congrArg (fun z => C.hcomp z (C.id₂ d.inv)) e.triangle_right
    rw [C.hcomp_id e.inv d.inv] at heR
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at heR
    exact heR

/-! ### Unmating Operators (`s2UnmateR`, `s2UnmateNat`, `s2MateNat`) and Laws -/

/-- Right-handed 1-sided unmate: inverse to `s2MateR`. -/
def s2UnmateR {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {u : C.Hom y x}
    (Φ : C.Hom2 (C.comp₁ u e.to) (C.id₁ x)) :
    C.Hom2 u e.inv :=
  C.vcomp (C.eqToHom₂ (C.id_comp₁ e.inv))
    (C.vcomp (C.hcomp Φ (C.id₂ e.inv))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ u e.to e.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ u) e.εInv)
          (C.eqToHom₂ (C.comp₁_id u).symm))))

theorem s2UnmateR_s2MateR {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) {u : C.Hom y x} (φInv : C.Hom2 u e.inv) :
    s2UnmateR e.toS2Equiv (s2MateR e.toS2Equiv φInv) = φInv := by
  unfold s2UnmateR s2MateR
  rw [s2_hcomp_vcomp_left]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp φInv (C.id₂ e.to)) (C.id₂ e.inv)),
      ← s2_assoc_symm_nat C φInv (C.id₂ e.to) (C.id₂ e.inv), C.hcomp_id e.to e.inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp φInv (C.id₂ (C.comp₁ e.to e.inv))),
      s2_interchange_LR C φInv e.εInv]
  simp only [C.vcomp_assoc]
  rw [← s2_comp_id_symm_nat C φInv,
      ← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) e.εInv) (C.eqToHom₂ (C.comp₁_id e.inv).symm)]
  have h1 :
      C.vcomp (C.eqToHom₂ (C.id_comp₁ e.inv))
        (C.vcomp (C.hcomp e.ηInv (C.id₂ e.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv).symm)
            (C.vcomp (C.hcomp (C.id₂ e.inv) e.εInv)
              (C.eqToHom₂ (C.comp₁_id e.inv).symm)))) = C.id₂ e.inv := e.triangle_right_inv
  have h2 := congrArg (fun z => C.vcomp z φInv) h1
  rw [C.id_vcomp] at h2
  simp only [C.vcomp_assoc] at h2 ⊢
  exact h2

/-- 2-sided naturality unmate: sends `Φ : q • eL.to ⇛ eR.to • p` to `eR.inv • q ⇛ p • eL.inv`. -/
def s2UnmateNat {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x' z)
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR.to p)) :
    C.Hom2 (C.comp₁ eR.inv q) (C.comp₁ p eL.inv) :=
  C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p eL.inv)))
    (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p eL.inv)))
      (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ eR.inv) (C.assoc₁ eR.to p eL.inv)).trans
          (C.assoc₁ eR.inv eR.to (C.comp₁ p eL.inv)).symm))
        (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp Φ (C.id₂ eL.inv)))
          (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.eqToHom₂ (C.assoc₁ q eL.to eL.inv).symm))
            (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.id₂ q) eL.εInv))
              (C.hcomp (C.id₂ eR.inv) (C.eqToHom₂ (C.comp₁_id q).symm)))))))

/-- 2-sided naturality mate: inverse to `s2UnmateNat`, sends `φ : eR.inv • q ⇛ p • eL.inv`
to `q • eL.to ⇛ eR.to • p`. -/
def s2MateNat {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x' z)
    {p : C.Hom x x'} {q : C.Hom y z}
    (φ : C.Hom2 (C.comp₁ eR.inv q) (C.comp₁ p eL.inv)) :
    C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR.to p) :=
  C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ eR.to p)))
    (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv)
      (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ eR.to) (C.assoc₁ p eL.inv eL.to)).trans
          (C.assoc₁ eR.to p (C.comp₁ eL.inv eL.to)).symm))
        (C.vcomp (C.hcomp (C.id₂ eR.to) (C.hcomp φ (C.id₂ eL.to)))
          (C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.to eR.inv (C.comp₁ q eL.to)).trans
              (congrArg (C.comp₁ eR.to) (C.assoc₁ eR.inv q eL.to).symm)))
            (C.vcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ q eL.to)))
              (C.eqToHom₂ (C.id_comp₁ (C.comp₁ q eL.to)).symm))))))

theorem s2MateNat_s2UnmateNat {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2AdjEquiv C x y) (eR : S2AdjEquiv C x' z)
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR.to p)) :
    s2MateNat eL.toS2Equiv eR.toS2Equiv (s2UnmateNat eL.toS2Equiv eR.toS2Equiv Φ) = Φ := by
  unfold s2MateNat s2UnmateNat
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hPullR :
      C.hcomp (C.id₂ eR.to) (C.hcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p eL.inv))) (C.id₂ eL.to)) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.to (C.id₁ x') (C.comp₁ p (C.comp₁ eL.inv eL.to))).trans
            (congrArg (C.comp₁ eR.to)
              ((congrArg (C.comp₁ (C.id₁ x')) (C.assoc₁ p eL.inv eL.to).symm).trans
                (C.assoc₁ (C.id₁ x') (C.comp₁ p eL.inv) eL.to).symm))))
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.id₂ (C.comp₁ p (C.comp₁ eL.inv eL.to))))
          (C.eqToHom₂ ((congrArg (C.comp₁ eR.to)
            ((C.assoc₁ (C.comp₁ eR.inv eR.to) (C.comp₁ p eL.inv) eL.to).trans
              (congrArg (C.comp₁ (C.comp₁ eR.inv eR.to)) (C.assoc₁ p eL.inv eL.to)))).trans
            (C.assoc₁ eR.to (C.comp₁ eR.inv eR.to) (C.comp₁ p (C.comp₁ eL.inv eL.to))).symm))) := by
    have hA := s2_assoc_nat C eR.ηInv (C.id₂ (C.comp₁ p eL.inv)) (C.id₂ eL.to)
    rw [C.hcomp_id (C.comp₁ p eL.inv) eL.to] at hA
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ x') (C.comp₁ p eL.inv) eL.to).symm)) hA
    rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at hA1
    have hA2 := C.hcomp_eqToHom₂_right_comm eR.ηInv (C.assoc₁ p eL.inv eL.to)
    have hA3 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x')) (C.assoc₁ p eL.inv eL.to).symm))) hA2
    rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at hA3
    have hB := s2_assoc_nat C (C.id₂ eR.to) eR.ηInv (C.id₂ (C.comp₁ p (C.comp₁ eL.inv eL.to)))
    have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.to (C.comp₁ eR.inv eR.to) (C.comp₁ p (C.comp₁ eL.inv eL.to))).symm)) hB
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at hB1
    rw [hA1, hA3]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    rw [← hB1]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hPullEtaL :
      C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv =
      C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.id₁ x))
            (congrArg (fun w => C.comp₁ w p) (C.comp₁_id eR.to))))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to (C.id₁ x')) p (C.id₁ x)).symm)
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to (C.id₁ x'))) (C.hcomp (C.id₂ p) eL.ηInv))
            (C.eqToHom₂ ((congrArg (fun w => C.comp₁ w (C.comp₁ eL.inv eL.to))
                (congrArg (fun w => C.comp₁ w p) (C.comp₁_id eR.to)).symm).trans
              (C.assoc₁ (C.comp₁ eR.to (C.id₁ x')) p (C.comp₁ eL.inv eL.to)))))) := by
    have hA := C.hcomp_eqToHom₂_left_comm (congrArg (fun w => C.comp₁ w p) (C.comp₁_id eR.to)).symm eL.ηInv
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.id₁ x))
      (congrArg (fun w => C.comp₁ w p) (C.comp₁_id eR.to))))) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    rw [hA1]
    have hB := s2_assoc_nat C (C.id₂ (C.comp₁ eR.to (C.id₁ x'))) (C.id₂ p) eL.ηInv
    rw [C.hcomp_id (C.comp₁ eR.to (C.id₁ x')) p] at hB
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to (C.id₁ x')) p (C.id₁ x)).symm)) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    rw [hB1]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [hPullR, hPullEtaL]
  simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to (C.id₁ x'))) (C.hcomp (C.id₂ p) eL.ηInv))
        (C.hcomp (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.id₂ (C.comp₁ p (C.comp₁ eL.inv eL.to)))),
      ← s2_interchange_LR C (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.hcomp (C.id₂ p) eL.ηInv)]
  simp only [C.vcomp_assoc]
  have hPullPhi :
      C.hcomp (C.id₂ eR.to) (C.hcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp Φ (C.id₂ eL.inv))) (C.id₂ eL.to)) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ (C.comp₁ eR.to p) eL.inv) eL.to)).trans
            (congrArg (C.comp₁ eR.to) (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ eR.to p) eL.inv) eL.to).symm)))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to)))
          (C.eqToHom₂ ((congrArg (C.comp₁ eR.to) (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ q eL.to) eL.inv) eL.to)).trans
            (C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ (C.comp₁ q eL.to) eL.inv) eL.to)).symm))) := by
    have hA := s2_assoc_nat C (C.id₂ eR.inv) (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to)
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ eR.to p) eL.inv) eL.to).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    rw [hA1]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    have hB := s2_assoc_nat C (C.id₂ eR.to) (C.id₂ eR.inv) (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to))
    rw [C.hcomp_id eR.to eR.inv] at hB
    have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ (C.comp₁ q eL.to) eL.inv) eL.to)).symm)) hB
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1
    rw [← hB1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hPullEpsL :
      C.hcomp (C.id₂ eR.to) (C.hcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.id₂ q) eL.εInv)) (C.id₂ eL.to)) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ q (C.comp₁ eL.to eL.inv)) eL.to)).trans
            (congrArg (C.comp₁ eR.to) (C.assoc₁ eR.inv (C.comp₁ q (C.comp₁ eL.to eL.inv)) eL.to).symm)))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to)))
          (C.eqToHom₂ ((congrArg (C.comp₁ eR.to) (C.assoc₁ eR.inv (C.comp₁ q (C.id₁ y)) eL.to)).trans
            (C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ q (C.id₁ y)) eL.to)).symm))) := by
    have hA := s2_assoc_nat C (C.id₂ eR.inv) (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to)
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ q (C.comp₁ eL.to eL.inv)) eL.to).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    rw [hA1]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    have hB := s2_assoc_nat C (C.id₂ eR.to) (C.id₂ eR.inv) (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to))
    rw [C.hcomp_id eR.to eR.inv] at hB
    have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ (C.comp₁ q (C.id₁ y)) eL.to)).symm)) hB
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1
    rw [← hB1]
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hPullEtaL2 :
      C.hcomp (C.id₂ (C.comp₁ eR.to (C.comp₁ eR.inv eR.to))) (C.hcomp (C.id₂ p) eL.ηInv) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ (C.comp₁ eR.to eR.inv) eR.to (C.comp₁ p (C.id₁ x))).symm.trans
            (congrArg (fun w => C.comp₁ w (C.comp₁ p (C.id₁ x))) (C.assoc₁ eR.to eR.inv eR.to))))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to p (C.id₁ x)))
              (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv)
                (C.eqToHom₂ (C.assoc₁ eR.to p (C.comp₁ eL.inv eL.to)).symm))))
          (C.eqToHom₂ ((congrArg (fun w => C.comp₁ w (C.comp₁ p (C.comp₁ eL.inv eL.to))) (C.assoc₁ eR.to eR.inv eR.to).symm).trans
            (C.assoc₁ (C.comp₁ eR.to eR.inv) eR.to (C.comp₁ p (C.comp₁ eL.inv eL.to)))))) := by
    have hA := C.hcomp_eqToHom₂_left_comm (C.assoc₁ eR.to eR.inv eR.to) (C.hcomp (C.id₂ p) eL.ηInv)
    have hA1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (congrArg (fun u => C.comp₁ u (C.comp₁ p (C.comp₁ eL.inv eL.to))) (C.assoc₁ eR.to eR.inv eR.to).symm))) hA
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hA1
    rw [← hA1]
    have hB := s2_assoc_nat C (C.id₂ (C.comp₁ eR.to eR.inv)) (C.id₂ eR.to) (C.hcomp (C.id₂ p) eL.ηInv)
    rw [C.hcomp_id (C.comp₁ eR.to eR.inv) eR.to] at hB
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to eR.inv) eR.to (C.comp₁ p (C.id₁ x))).symm)) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    rw [hB1]
    have hC := s2_assoc_nat C (C.id₂ eR.to) (C.id₂ p) eL.ηInv
    rw [C.hcomp_id eR.to p] at hC
    have hC1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.to p (C.comp₁ eL.inv eL.to)).symm)) hC
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hC1
    rw [← hC1]
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq]
  rw [hPullPhi, hPullEpsL, hPullEtaL2]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hInnerL :
      C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to p) eL.inv eL.to))
          (C.vcomp (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to))
            (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eL.to) (C.assoc₁ q eL.to eL.inv).symm))
              (C.vcomp (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to))
                (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eL.to) (C.comp₁_id q).symm)))))) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ eR.to p)).symm) Φ := by
    have h1 := s2_assoc_nat C Φ (C.id₂ eL.inv) (C.id₂ eL.to)
    rw [C.hcomp_id eL.inv eL.to] at h1
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to p) eL.inv eL.to))
          (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to)), h1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv)
          (C.hcomp Φ (C.id₂ (C.comp₁ eL.inv eL.to))),
        ← s2_interchange_LR C Φ eL.ηInv]
    simp only [C.vcomp_assoc]
    have h2 :
        C.vcomp (C.hcomp (C.id₂ (C.comp₁ q eL.to)) eL.ηInv)
          (C.vcomp (C.eqToHom₂ ((congrArg (fun w => C.comp₁ w eL.to) (C.assoc₁ q eL.to eL.inv).symm).trans
              (C.assoc₁ (C.comp₁ q eL.to) eL.inv eL.to)))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to))
              (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eL.to) (C.comp₁_id q).symm)))) =
        C.eqToHom₂ (C.comp₁_id (C.comp₁ q eL.to)).symm := by
      have hA := s2_assoc_nat C (C.id₂ q) (C.id₂ eL.to) eL.ηInv
      rw [C.hcomp_id q eL.to] at hA
      have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ q eL.to (C.id₁ x)).symm)) hA
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
      have hB := s2_assoc_nat C (C.id₂ q) eL.εInv (C.id₂ eL.to)
      have hB1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ q (C.comp₁ eL.to eL.inv) eL.to).symm)) hB
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
      rw [hA1, hB1]
      simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      have htri := congrArg (C.hcomp (C.id₂ q)) eL.triangle_left_inv
      rw [C.hcomp_id q eL.to] at htri
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at htri
      have htri' := congrArg (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ q) (C.comp₁_id eL.to).symm).trans (C.assoc₁ q eL.to (C.id₁ x)).symm))) htri
      rw [C.vcomp_id] at htri'
      simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp] at htri'
      exact htri'
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ q eL.to) eL.inv eL.to)) (C.eqToHom₂ _),
        s2_eqToHom₂_vcomp, h2]
    exact (s2_comp_id_symm_nat C Φ).symm
  have hInnerL' := congrArg (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv))) hInnerL
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at hInnerL'
  have hTail :
      C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv))
        (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (C.assoc₁ (C.comp₁ eR.to p) eL.inv eL.to)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to)))
            (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (congrArg (fun w => C.comp₁ w eL.to) (C.assoc₁ q eL.to eL.inv).symm)))
              (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to)))))) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (C.comp₁_id (C.comp₁ eR.to p)).symm))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) Φ)
          (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (congrArg (fun w => C.comp₁ w eL.to) (C.comp₁_id q))))) := by
    have h0 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (congrArg (fun u => C.comp₁ u eL.to) (C.comp₁_id q))))) hInnerL'
    simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h0
    exact h0
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to))) (C.eqToHom₂ _),
      ← C.vcomp_assoc (C.eqToHom₂ _) (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp (C.id₂ q) eL.εInv) (C.id₂ eL.to))) _),
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to))),
      ← C.vcomp_assoc (C.eqToHom₂ _) (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.hcomp Φ (C.id₂ eL.inv)) (C.id₂ eL.to))) _),
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) (C.hcomp (C.id₂ (C.comp₁ eR.to p)) eL.ηInv))]
  -- Re-associate so `hTail` matches cleanly:
  have hTail2 := congrArg (fun w => C.vcomp w
    (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to eR.inv)) (congrArg (fun u => C.comp₁ u eL.to) (C.comp₁_id q).symm)))
      (C.vcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ q eL.to)))
        (C.eqToHom₂ (C.id_comp₁ (C.comp₁ q eL.to)).symm)))) hTail
  simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTail2 ⊢
  rw [hTail2]
  simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to eR.inv)) Φ) (C.hcomp eR.εInv (C.id₂ (C.comp₁ q eL.to))),
      ← s2_interchange_LR C eR.εInv Φ]
  simp only [C.vcomp_assoc]
  have hStripId :
      C.hcomp (C.id₂ (C.id₁ z)) Φ =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ eR.to p)).symm)
        (C.vcomp Φ (C.eqToHom₂ (C.id_comp₁ (C.comp₁ q eL.to)))) := by
    have h0 := C.id_hcomp Φ
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ eR.to p)).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  have hReassocEps :
      C.hcomp eR.εInv (C.id₂ (C.comp₁ eR.to p)) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to eR.inv) eR.to p))
        (C.vcomp (C.hcomp (C.hcomp eR.εInv (C.id₂ eR.to)) (C.id₂ p))
          (C.eqToHom₂ (C.assoc₁ (C.id₁ z) eR.to p).symm)) := by
    rw [← C.hcomp_id eR.to p]
    have h0 := s2_assoc_nat C eR.εInv (C.id₂ eR.to) (C.id₂ p)
    have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.id₁ z) eR.to p).symm)) h0
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
    exact h1.symm
  have hReassocEta :
      C.hcomp (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.id₂ (C.comp₁ p (C.id₁ x))) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to (C.id₁ x'))) (C.comp₁_id p)).symm)
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.id₂ p))
          (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to (C.comp₁ eR.inv eR.to))) (C.comp₁_id p)))) := by
    have h0 := C.hcomp_eqToHom₂_right_comm (C.hcomp (C.id₂ eR.to) eR.ηInv) (C.comp₁_id p)
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.to (C.id₁ x'))) (C.comp₁_id p)).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  rw [hStripId, hReassocEps, hReassocEta]
  simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have heR := congrArg (fun w => C.hcomp w (C.id₂ p)) eR.triangle_left_inv
  rw [C.hcomp_id eR.to p] at heR
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at heR
  have heR' := congrArg (fun w => C.vcomp w Φ) heR
  rw [C.id_vcomp] at heR'
  simp only [C.vcomp_assoc] at heR' ⊢
  exact heR'

/-- Injectivity of `s2UnmateNat`: to prove `Φ = Ψ`, it suffices to prove their unmates agree. -/
theorem s2UnmateNat_inj {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2AdjEquiv C x y) (eR : S2AdjEquiv C x' z)
    {p : C.Hom x x'} {q : C.Hom y z}
    {Φ Ψ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR.to p)}
    (h : s2UnmateNat eL.toS2Equiv eR.toS2Equiv Φ = s2UnmateNat eL.toS2Equiv eR.toS2Equiv Ψ) :
    Φ = Ψ := by
  have h1 := congrArg (s2MateNat eL.toS2Equiv eR.toS2Equiv) h
  rw [s2MateNat_s2UnmateNat, s2MateNat_s2UnmateNat] at h1
  exact h1

/-- Precomposing `Φ` with `α * id₂ eL.to` precomposes `s2UnmateNat` with `id₂ eR.inv * α`. -/
theorem s2UnmateNat_vcomp_left {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x' z)
    {p : C.Hom x x'} {q₁ q₂ : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q₂ eL.to) (C.comp₁ eR.to p)) (α : C.Hom2 q₁ q₂) :
    s2UnmateNat eL eR (C.vcomp Φ (C.hcomp α (C.id₂ eL.to))) =
      C.vcomp (s2UnmateNat eL eR Φ) (C.hcomp (C.id₂ eR.inv) α) := by
  unfold s2UnmateNat
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
  congr 1; congr 1; congr 1; congr 1
  rw [← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_right,
      ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_right]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp α (C.id₂ eL.to)) (C.id₂ eL.inv)),
      ← s2_assoc_symm_nat C α (C.id₂ eL.to) (C.id₂ eL.inv), C.hcomp_id eL.to eL.inv,
      C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp α (C.id₂ (C.comp₁ eL.to eL.inv))),
      s2_interchange_LR C α eL.εInv, C.vcomp_assoc,
      ← s2_comp_id_symm_nat C α]

/-- Postcomposing `Φ` with `id₂ eR.to * β` postcomposes `s2UnmateNat` with `β * id₂ eL.inv`. -/
theorem s2UnmateNat_vcomp_right {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x' z)
    {p₁ p₂ : C.Hom x x'} {q : C.Hom y z}
    (β : C.Hom2 p₁ p₂) (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR.to p₁)) :
    s2UnmateNat eL eR (C.vcomp (C.hcomp (C.id₂ eR.to) β) Φ) =
      C.vcomp (C.hcomp β (C.id₂ eL.inv)) (s2UnmateNat eL eR Φ) := by
  unfold s2UnmateNat
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
  have h1 :
      C.hcomp (C.id₂ eR.inv) (C.hcomp (C.hcomp (C.id₂ eR.to) β) (C.id₂ eL.inv)) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.inv eR.to (C.comp₁ p₂ eL.inv)).trans
            (congrArg (C.comp₁ eR.inv) (C.assoc₁ eR.to p₂ eL.inv).symm)))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.inv eR.to)) (C.hcomp β (C.id₂ eL.inv)))
          (C.eqToHom₂ ((congrArg (C.comp₁ eR.inv) (C.assoc₁ eR.to p₁ eL.inv)).trans
            (C.assoc₁ eR.inv eR.to (C.comp₁ p₁ eL.inv)).symm))) := by
    have hA := s2_assoc_nat C (C.id₂ eR.to) β (C.id₂ eL.inv)
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to p₂ eL.inv).symm)) hA
    rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.id_vcomp] at hA1
    rw [hA1]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    have hB := s2_assoc_nat C (C.id₂ eR.inv) (C.id₂ eR.to) (C.hcomp β (C.id₂ eL.inv))
    rw [C.hcomp_id eR.inv eR.to] at hB
    have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.inv eR.to (C.comp₁ p₁ eL.inv)).symm)) hB
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, C.vcomp_id] at hB1
    rw [← hB1]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [h1]
  simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id,
    s2_eqToHom₂_self, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p₂ eL.inv)))
        (C.hcomp (C.id₂ (C.comp₁ eR.inv eR.to)) (C.hcomp β (C.id₂ eL.inv))),
      s2_interchange_LR C eR.ηInv (C.hcomp β (C.id₂ eL.inv))]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p₂ eL.inv)))
        (C.hcomp (C.id₂ (C.id₁ x')) (C.hcomp β (C.id₂ eL.inv))),
      C.id_hcomp (C.hcomp β (C.id₂ eL.inv)), C.vcomp_assoc]

/-- Unmating `e.toFun.natInv m` of a `PseudonaturalAdjointEquiv` into `Bicategory.ofStrict2Cat C`
recovers `e.invFun.natHom m`. -/
theorem s2UnmateNat_psNatInv {B : Bicategory} {C : Strict2Cat}
    {P Q : Pseudofunctor B (Bicategory.ofStrict2Cat C)}
    (e : PseudonaturalAdjointEquiv P Q) {a b : B.Obj} (m : B.Hom a b) :
    s2UnmateNat (S2Equiv.ofPsNatAdjEquiv e a) (S2Equiv.ofPsNatAdjEquiv e b)
      (e.toFun.natInv m) = e.invFun.natHom m := by
  let ea := S2AdjEquiv.ofPsNatAdjEquiv e a
  let eb := S2AdjEquiv.ofPsNatAdjEquiv e b
  let enat := S2EquivNat.ofPsNatAdjEquiv e m
  let ni : C.Hom2 (C.comp₁ (Q.mapHom m) ea.to) (C.comp₁ eb.to (P.mapHom m)) := e.toFun.natInv m
  let nh : C.Hom2 (C.comp₁ eb.to (P.mapHom m)) (C.comp₁ (Q.mapHom m) ea.to) := e.toFun.natHom m
  let ih : C.Hom2 (C.comp₁ eb.inv (Q.mapHom m)) (C.comp₁ (P.mapHom m) ea.inv) := e.invFun.natHom m
  have hEps := enat.εInv_nat
  change s2UnmateNat ea.toS2Equiv eb.toS2Equiv ni = ih
  unfold s2UnmateNat
  have hEps' :
      C.vcomp (C.hcomp ni (C.id₂ ea.inv))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (Q.mapHom m) ea.to ea.inv).symm)
          (C.vcomp (C.hcomp (C.id₂ (Q.mapHom m)) ea.εInv)
            (C.eqToHom₂ (C.comp₁_id (Q.mapHom m)).symm))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eb.to (P.mapHom m) ea.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ eb.to) ih)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eb.to eb.inv (Q.mapHom m)))
            (C.vcomp (C.hcomp eb.εInv (C.id₂ (Q.mapHom m)))
              (C.eqToHom₂ (C.id_comp₁ (Q.mapHom m)).symm)))) := by
    dsimp only [enat, S2EquivNat.ofPsNatAdjEquiv] at hEps
    change C.vcomp (C.eqToHom₂ (C.assoc₁ (Q.mapHom m) ea.to ea.inv))
        (C.vcomp (C.hcomp nh (C.id₂ ea.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eb.to (P.mapHom m) ea.inv).symm)
            (C.vcomp (C.hcomp (C.id₂ eb.to) ih)
              (C.vcomp (C.eqToHom₂ (C.assoc₁ eb.to eb.inv (Q.mapHom m)))
                (C.vcomp (C.hcomp eb.εInv (C.id₂ (Q.mapHom m)))
                  (C.eqToHom₂ (C.id_comp₁ (Q.mapHom m)).symm)))))) =
      C.vcomp (C.hcomp (C.id₂ (Q.mapHom m)) ea.εInv) (C.eqToHom₂ (C.comp₁_id (Q.mapHom m)).symm) at hEps
    have hNI : C.vcomp ni nh = C.id₂ (C.comp₁ eb.to (P.mapHom m)) := e.toFun.nat_inv_hom m
    have h0 := congrArg (fun w => C.vcomp (C.hcomp ni (C.id₂ ea.inv))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ (Q.mapHom m) ea.to ea.inv).symm) w)) hEps
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, C.id_vcomp] at h0
    rw [← C.vcomp_assoc (C.hcomp ni (C.id₂ ea.inv)) (C.hcomp nh (C.id₂ ea.inv)),
        ← s2_hcomp_vcomp_left, hNI, C.hcomp_id, C.id_vcomp] at h0
    exact h0.symm
  have hEpsW := congrArg (C.hcomp (C.id₂ eb.inv)) hEps'
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hEpsW ⊢
  rw [hEpsW]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hP1 :
      C.hcomp (C.id₂ eb.inv) (C.hcomp (C.id₂ eb.to) ih) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eb.inv eb.to (C.comp₁ (P.mapHom m) ea.inv)))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eb.inv eb.to)) ih)
          (C.eqToHom₂ (C.assoc₁ eb.inv eb.to (C.comp₁ eb.inv (Q.mapHom m))).symm)) := by
    rw [← C.hcomp_id eb.inv eb.to]
    have h0 := s2_assoc_nat C (C.id₂ eb.inv) (C.id₂ eb.to) ih
    have h1' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eb.inv eb.to (C.comp₁ eb.inv (Q.mapHom m))).symm)) h0
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
    exact h1'.symm
  have hP2 :
      C.hcomp (C.id₂ eb.inv) (C.hcomp eb.εInv (C.id₂ (Q.mapHom m))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eb.inv (C.comp₁ eb.to eb.inv) (Q.mapHom m)))
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ eb.inv) eb.εInv) (C.id₂ (Q.mapHom m)))
          (C.eqToHom₂ (C.assoc₁ eb.inv (C.id₁ _) (Q.mapHom m)).symm)) := by
    have h0 := s2_assoc_nat C (C.id₂ eb.inv) eb.εInv (C.id₂ (Q.mapHom m))
    have h1' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eb.inv (C.id₁ _) (Q.mapHom m)).symm)) h0
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
    exact h1'.symm
  rw [hP1, hP2]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [← C.vcomp_assoc (C.hcomp eb.ηInv (C.id₂ (C.comp₁ (P.mapHom m) ea.inv)))
        (C.hcomp (C.id₂ (C.comp₁ eb.inv eb.to)) ih),
      s2_interchange_LR C eb.ηInv ih]
  simp only [C.vcomp_assoc]
  have hP3 :
      C.hcomp (C.id₂ (C.id₁ _)) ih =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (P.mapHom m) ea.inv)).symm)
        (C.vcomp ih (C.eqToHom₂ (C.id_comp₁ (C.comp₁ eb.inv (Q.mapHom m))))) := by
    have h0 := C.id_hcomp ih
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (P.mapHom m) ea.inv)).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  have hP4 :
      C.hcomp eb.ηInv (C.id₂ (C.comp₁ eb.inv (Q.mapHom m))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ _) eb.inv (Q.mapHom m)))
        (C.vcomp (C.hcomp (C.hcomp eb.ηInv (C.id₂ eb.inv)) (C.id₂ (Q.mapHom m)))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ eb.inv eb.to) eb.inv (Q.mapHom m)).symm)) := by
    rw [← C.hcomp_id eb.inv (Q.mapHom m)]
    have h0 := s2_assoc_nat C eb.ηInv (C.id₂ eb.inv) (C.id₂ (Q.mapHom m))
    have h1' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.comp₁ eb.inv eb.to) eb.inv (Q.mapHom m)).symm)) h0
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1'
    exact h1'.symm
  rw [hP3, hP4]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hTri := congrArg (fun w => C.hcomp w (C.id₂ (Q.mapHom m))) eb.triangle_right_inv
  rw [C.hcomp_id eb.inv (Q.mapHom m)] at hTri
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTri
  rw [hTri, C.vcomp_id]

/-- Identity `S2AdjEquiv` on an object `x`. -/
def S2AdjEquiv.id (C : Strict2Cat) (x : C.Obj) : S2AdjEquiv C x x where
  to := C.id₁ x
  inv := C.id₁ x
  η := C.eqToHom₂ (C.id_comp₁ (C.id₁ x)).symm
  ηInv := C.eqToHom₂ (C.id_comp₁ (C.id₁ x))
  ε := C.eqToHom₂ (C.id_comp₁ (C.id₁ x))
  εInv := C.eqToHom₂ (C.id_comp₁ (C.id₁ x)).symm
  η_hom_inv := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  η_inv_hom := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  ε_hom_inv := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  ε_inv_hom := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  triangle_left := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self]
  triangle_right := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self]

/-- Unmating along `rebind` reduces to unmating along the underlying `S2Equiv`s. -/
theorem s2UnmateNat_rebind {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x' z)
    {toL : C.Hom x y} {invL : C.Hom y x} (htoL : toL = eL.to) (hinvL : invL = eL.inv)
    {toR : C.Hom x' z} {invR : C.Hom z x'} (htoR : toR = eR.to) (hinvR : invR = eR.inv)
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q toL) (C.comp₁ toR p)) :
    s2UnmateNat (eL.rebind htoL hinvL) (eR.rebind htoR hinvR) Φ =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) hinvL.symm))
        (C.vcomp (s2UnmateNat eL eR
            (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w p) htoR))
              (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) htoL.symm)))))
          (C.eqToHom₂ (congrArg (fun w => C.comp₁ w q) hinvR))) := by
  subst htoL; subst hinvL; subst htoR; subst hinvR
  unfold s2UnmateNat
  dsimp only [S2Equiv.rebind]
  simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

/-- Unmating a 1-sided mate `s2MateR` against `S2AdjEquiv.id` recovers `φInv`. -/
theorem s2UnmateNat_of_s2MateR {C : Strict2Cat} {x y : C.Obj}
    (eL : S2AdjEquiv C x y) {u : C.Hom y x} (φInv : C.Hom2 u eL.inv) :
    s2UnmateNat eL.toS2Equiv (S2AdjEquiv.id C x).toS2Equiv
        (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.id₁ x)).symm) (s2MateR eL.toS2Equiv φInv)) =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm)
        (C.vcomp φInv (C.eqToHom₂ (C.id_comp₁ u))) := by
  have h1 := s2UnmateR_s2MateR eL φInv
  unfold s2UnmateNat
  dsimp only [S2AdjEquiv.id]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hStrip :
      C.hcomp (C.id₂ (C.id₁ x)) (s2UnmateR eL.toS2Equiv (s2MateR eL.toS2Equiv φInv)) =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm)
        (C.vcomp φInv (C.eqToHom₂ (C.id_comp₁ u))) := by
    rw [h1]
    have h0 := C.id_hcomp φInv
    have h0' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
    exact h0'
  rw [← hStrip]
  unfold s2UnmateR
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
    C.vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Unmating a 2-sided mate `s2MateLR` recovers `φInv`. -/
theorem s2UnmateNat_of_s2MateLR {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2AdjEquiv C x y) (eR : S2AdjEquiv C x z)
    {a : C.Hom y z} (φInv : C.Hom2 (C.comp₁ eR.inv a) eL.inv) :
    s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp (C.eqToHom₂ (C.comp₁_id eR.to).symm) (s2MateLR eL.toS2Equiv eR.toS2Equiv a φInv)) =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm) φInv := by
  rw [s2MateLR_eq]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, C.id_vcomp]
  rw [s2UnmateNat_vcomp_right eL.toS2Equiv eR.toS2Equiv (s2MateR eL.toS2Equiv φInv)]
  -- Simplify the remaining `s2UnmateNat` of `eR.εInv * id₂ (a • eL.to)` via `eR.triangle_right_inv`
  have hRest :
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to).symm))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)))
            (C.vcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to)))
              (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to)).symm)))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.inv a) eL.to eL.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.inv a)) eL.εInv)
          (C.eqToHom₂ (C.comp₁_id (C.comp₁ eR.inv a)).symm)) := by
    unfold s2UnmateNat
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hP1 :
        C.hcomp (C.id₂ eR.inv) (C.hcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to))) (C.id₂ eL.inv)) =
        C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.inv (C.comp₁ eR.to eR.inv) (C.comp₁ (C.comp₁ a eL.to) eL.inv)).trans
              (congrArg (C.comp₁ eR.inv) (C.assoc₁ (C.comp₁ eR.to eR.inv) (C.comp₁ a eL.to) eL.inv).symm)))
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ eR.inv) eR.εInv) (C.id₂ (C.comp₁ (C.comp₁ a eL.to) eL.inv)))
            (C.eqToHom₂ ((congrArg (C.comp₁ eR.inv) (C.assoc₁ (C.id₁ z) (C.comp₁ a eL.to) eL.inv)).trans
              (C.assoc₁ eR.inv (C.id₁ z) (C.comp₁ (C.comp₁ a eL.to) eL.inv)).symm))) := by
      have hA := s2_assoc_nat C eR.εInv (C.id₂ (C.comp₁ a eL.to)) (C.id₂ eL.inv)
      rw [C.hcomp_id (C.comp₁ a eL.to) eL.inv] at hA
      have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to eR.inv) (C.comp₁ a eL.to) eL.inv).symm)) hA
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
      rw [hA1]
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
      have hB := s2_assoc_nat C (C.id₂ eR.inv) eR.εInv (C.id₂ (C.comp₁ (C.comp₁ a eL.to) eL.inv))
      have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.inv (C.id₁ z) (C.comp₁ (C.comp₁ a eL.to) eL.inv)).symm)) hB
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1
      rw [← hB1]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hP2 :
        C.hcomp eR.ηInv (C.id₂ (C.comp₁ (C.comp₁ (C.comp₁ eR.inv a) eL.to) eL.inv)) =
        C.vcomp (C.eqToHom₂ ((C.assoc₁ (C.id₁ x) eR.inv (C.comp₁ (C.comp₁ a eL.to) eL.inv)).trans
              (congrArg (C.comp₁ (C.id₁ x))
                ((C.assoc₁ eR.inv (C.comp₁ a eL.to) eL.inv).symm.trans
                  (congrArg (fun w => C.comp₁ w eL.inv) (C.assoc₁ eR.inv a eL.to).symm)))))
          (C.vcomp (C.hcomp (C.hcomp eR.ηInv (C.id₂ eR.inv)) (C.id₂ (C.comp₁ (C.comp₁ a eL.to) eL.inv)))
            (C.eqToHom₂ ((congrArg (C.comp₁ (C.comp₁ eR.inv eR.to))
                  ((congrArg (fun w => C.comp₁ w eL.inv) (C.assoc₁ eR.inv a eL.to)).trans
                    (C.assoc₁ eR.inv (C.comp₁ a eL.to) eL.inv))).trans
              (C.assoc₁ (C.comp₁ eR.inv eR.to) eR.inv (C.comp₁ (C.comp₁ a eL.to) eL.inv)).symm))) := by
      have h0 := C.hcomp_eqToHom₂_right_comm eR.ηInv
        ((congrArg (fun w => C.comp₁ w eL.inv) (C.assoc₁ eR.inv a eL.to)).trans
          (C.assoc₁ eR.inv (C.comp₁ a eL.to) eL.inv))
      have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x))
        ((congrArg (fun w => C.comp₁ w eL.inv) (C.assoc₁ eR.inv a eL.to)).trans
          (C.assoc₁ eR.inv (C.comp₁ a eL.to) eL.inv))).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
      rw [h0']
      rw [← C.hcomp_id eR.inv (C.comp₁ (C.comp₁ a eL.to) eL.inv)]
      have hB := s2_assoc_nat C eR.ηInv (C.id₂ eR.inv) (C.id₂ (C.comp₁ (C.comp₁ a eL.to) eL.inv))
      have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.inv eR.to) eR.inv (C.comp₁ (C.comp₁ a eL.to) eL.inv)).symm)) hB
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1
      rw [← hB1]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    rw [hP1, hP2]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hTri := congrArg (fun w => C.hcomp w (C.id₂ (C.comp₁ (C.comp₁ a eL.to) eL.inv))) eR.triangle_right_inv
    rw [C.hcomp_id eR.inv (C.comp₁ (C.comp₁ a eL.to) eL.inv)] at hTri
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTri
    have hTri' := congrArg (fun w => C.vcomp (C.eqToHom₂ ((C.assoc₁ eR.inv (C.comp₁ a eL.to) eL.inv).symm.trans
        (congrArg (fun u => C.comp₁ u eL.inv) (C.assoc₁ eR.inv a eL.to).symm)))
      (C.vcomp w (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ eR.inv) (C.assoc₁ a eL.to eL.inv).symm))
        (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.id₂ a) eL.εInv))
          (C.eqToHom₂ (congrArg (C.comp₁ eR.inv) (C.comp₁_id a).symm)))))) hTri
    rw [C.id_vcomp] at hTri'
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTri'
    rw [hTri']
    have hA := s2_assoc_nat C (C.id₂ eR.inv) (C.id₂ a) eL.εInv
    rw [C.hcomp_id eR.inv a] at hA
    have hA1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.inv a (C.id₁ y)).symm)) hA
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hA1
    rw [← hA1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [hRest]
  have h1 := s2UnmateR_s2MateR eL φInv
  unfold s2UnmateR at h1
  have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm)) h1
  rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
  exact h1'

/-! ### Vertical & Horizontal Pasting and Gray Whiskering of `s2UnmateNat` -/

/-- Vertical pasting of two naturality 2-cells `Φ_top : q₂ • eM.to ⇛ eR.to • p₂`
and `Φ_bot : q₁ • eL.to ⇛ eM.to • p₁`. -/
def s2VPaste {C : Strict2Cat} {x x' x'' y y' y'' : C.Obj}
    (eL : S2Equiv C x y) (eM : S2Equiv C x' y') (eR : S2Equiv C x'' y'')
    {p₁ : C.Hom x x'} {p₂ : C.Hom x' x''} {q₁ : C.Hom y y'} {q₂ : C.Hom y' y''}
    (Φ_top : C.Hom2 (C.comp₁ q₂ eM.to) (C.comp₁ eR.to p₂))
    (Φ_bot : C.Hom2 (C.comp₁ q₁ eL.to) (C.comp₁ eM.to p₁)) :
    C.Hom2 (C.comp₁ (C.comp₁ q₂ q₁) eL.to) (C.comp₁ eR.to (C.comp₁ p₂ p₁)) :=
  C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to p₂ p₁))
    (C.vcomp (C.hcomp Φ_top (C.id₂ p₁))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ eM.to p₁).symm)
        (C.vcomp (C.hcomp (C.id₂ q₂) Φ_bot)
          (C.eqToHom₂ (C.assoc₁ q₂ q₁ eL.to)))))

theorem s2UnmateNat_vpaste {C : Strict2Cat} {x x' x'' y y' y'' : C.Obj}
    (eL : S2Equiv C x y) (eM : S2AdjEquiv C x' y') (eR : S2Equiv C x'' y'')
    {p₁ : C.Hom x x'} {p₂ : C.Hom x' x''} {q₁ : C.Hom y y'} {q₂ : C.Hom y' y''}
    (Φ_top : C.Hom2 (C.comp₁ q₂ eM.to) (C.comp₁ eR.to p₂))
    (Φ_bot : C.Hom2 (C.comp₁ q₁ eL.to) (C.comp₁ eM.to p₁)) :
    s2UnmateNat eL eR (s2VPaste eL eM.toS2Equiv eR Φ_top Φ_bot) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ p₂ p₁ eL.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ p₂) (s2UnmateNat eL eM.toS2Equiv Φ_bot))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ p₂ eM.inv q₁))
            (C.vcomp (C.hcomp (s2UnmateNat eM.toS2Equiv eR Φ_top) (C.id₂ q₁))
              (C.eqToHom₂ (C.assoc₁ eR.inv q₂ q₁).symm)))) := by
  symm
  let Ubot : C.Hom2 (C.comp₁ eM.inv q₁) (C.comp₁ p₁ eL.inv) := s2UnmateNat eL eM.toS2Equiv Φ_bot
  change C.vcomp (C.eqToHom₂ (C.assoc₁ p₂ p₁ eL.inv).symm)
      (C.vcomp (C.hcomp (C.id₂ p₂) Ubot)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ p₂ eM.inv q₁))
          (C.vcomp (C.hcomp (s2UnmateNat eM.toS2Equiv eR Φ_top) (C.id₂ q₁))
            (C.eqToHom₂ (C.assoc₁ eR.inv q₂ q₁).symm)))) =
    s2UnmateNat eL eR (s2VPaste eL eM.toS2Equiv eR Φ_top Φ_bot)
  -- Unfold `s2UnmateNat eM eR Φ_top` while keeping `Ubot` opaque
  unfold s2UnmateNat
  dsimp only [s2VPaste]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  -- Step 1: Slide `eR.ηInv` to the top past `id₂ p₂ * Ubot`
  have hS1 :
      C.hcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p₂ eM.inv))) (C.id₂ q₁) =
      C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ (C.id₁ x'')) (C.assoc₁ p₂ eM.inv q₁).symm).trans
            (C.assoc₁ (C.id₁ x'') (C.comp₁ p₂ eM.inv) q₁).symm))
        (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p₂ (C.comp₁ eM.inv q₁))))
          (C.eqToHom₂ ((C.assoc₁ (C.comp₁ eR.inv eR.to) (C.comp₁ p₂ eM.inv) q₁).trans
            (congrArg (C.comp₁ (C.comp₁ eR.inv eR.to)) (C.assoc₁ p₂ eM.inv q₁))))) := by
    have hA := s2_assoc_nat C eR.ηInv (C.id₂ (C.comp₁ p₂ eM.inv)) (C.id₂ q₁)
    rw [C.hcomp_id (C.comp₁ p₂ eM.inv) q₁] at hA
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ x'') (C.comp₁ p₂ eM.inv) q₁).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    rw [hA1]
    have hB := C.hcomp_eqToHom₂_right_comm eR.ηInv (C.assoc₁ p₂ eM.inv q₁)
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x'')) (C.assoc₁ p₂ eM.inv q₁).symm))) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    rw [hB1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hS2 :
      C.hcomp (C.id₂ p₂) Ubot =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p₂ (C.comp₁ p₁ eL.inv))))
        (C.vcomp (C.hcomp (C.id₂ (C.id₁ x'')) (C.hcomp (C.id₂ p₂) Ubot))
          (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p₂ (C.comp₁ eM.inv q₁))).symm)) := by
    have h0 := C.id_hcomp (C.hcomp (C.id₂ p₂) Ubot)
    have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p₂ (C.comp₁ eM.inv q₁))).symm)) h0
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
    exact h1.symm
  rw [hS1, hS2]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ x'')) (C.hcomp (C.id₂ p₂) Ubot))
        (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p₂ (C.comp₁ eM.inv q₁)))),
      ← s2_interchange_LR C eR.ηInv (C.hcomp (C.id₂ p₂) Ubot)]
  simp only [C.vcomp_assoc]
  -- Match outer `eR.ηInv` on both sides and strip `C.hcomp (C.id₂ eR.inv)`!
  have hTopMatch :
      C.hcomp eR.ηInv (C.id₂ (C.comp₁ p₂ (C.comp₁ p₁ eL.inv))) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x'')) (C.assoc₁ p₂ p₁ eL.inv)))
        (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ (C.comp₁ p₂ p₁) eL.inv)))
          (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.inv eR.to)) (C.assoc₁ p₂ p₁ eL.inv)).symm)) := by
    have h0 := C.hcomp_eqToHom₂_right_comm eR.ηInv (C.assoc₁ p₂ p₁ eL.inv).symm
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x'')) (C.assoc₁ p₂ p₁ eL.inv)))) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  rw [hTopMatch]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  -- Pull `id₂ eR.inv` out of every remaining factor on the LHS
  have hPullU :
      C.hcomp (C.id₂ (C.comp₁ eR.inv eR.to)) (C.hcomp (C.id₂ p₂) Ubot) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv eR.to (C.comp₁ p₂ (C.comp₁ p₁ eL.inv))).symm)
        (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.id₂ eR.to) (C.hcomp (C.id₂ p₂) Ubot)))
          (C.eqToHom₂ (C.assoc₁ eR.inv eR.to (C.comp₁ p₂ (C.comp₁ eM.inv q₁))))) := by
    rw [← C.hcomp_id eR.inv eR.to]
    have h0 := s2_assoc_nat C (C.id₂ eR.inv) (C.id₂ eR.to) (C.hcomp (C.id₂ p₂) Ubot)
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv eR.to (C.comp₁ p₂ (C.comp₁ p₁ eL.inv))).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  have hPullPhiT :
      C.hcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp Φ_top (C.id₂ eM.inv))) (C.id₂ q₁) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ eR.to p₂) eM.inv) q₁).symm)
        (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.hcomp Φ_top (C.id₂ eM.inv)) (C.id₂ q₁)))
          (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ q₂ eM.to) eM.inv) q₁))) := by
    have h0 := s2_assoc_nat C (C.id₂ eR.inv) (C.hcomp Φ_top (C.id₂ eM.inv)) (C.id₂ q₁)
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ (C.comp₁ eR.to p₂) eM.inv) q₁).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  have hPullEpsM :
      C.hcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.id₂ q₂) eM.εInv)) (C.id₂ q₁) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ q₂ (C.comp₁ eM.to eM.inv)) q₁).symm)
        (C.vcomp (C.hcomp (C.id₂ eR.inv) (C.hcomp (C.hcomp (C.id₂ q₂) eM.εInv) (C.id₂ q₁)))
          (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ q₂ (C.id₁ y')) q₁))) := by
    have h0 := s2_assoc_nat C (C.id₂ eR.inv) (C.hcomp (C.id₂ q₂) eM.εInv) (C.id₂ q₁)
    have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.inv (C.comp₁ q₂ (C.comp₁ eM.to eM.inv)) q₁).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
    exact h1
  rw [hPullU, hPullPhiT, hPullEpsM]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  -- Now both sides start with `eqToHom₂ (id_comp₁ _) ∘ (eR.ηInv * id₂ _) ∘ eqToHom₂ _ ∘ (id₂ eR.inv * _)`!
  -- Prove the inner equality (inside `id₂ eR.inv`):
  have hInner :
      (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
        (C.vcomp (C.hcomp (C.id₂ eR.to) (C.hcomp (C.id₂ p₂) Ubot))
          (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp Φ_top (C.id₂ eM.inv)) (C.id₂ q₁))
              (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                (C.vcomp (C.hcomp (C.hcomp (C.id₂ q₂) eM.εInv) (C.id₂ q₁))
                  (C.eqToHom₂ (by simp only [C.assoc₁, C.comp₁_id]))))))) :
        C.Hom2 (C.comp₁ q₂ q₁) (C.comp₁ (C.comp₁ eR.to (C.comp₁ p₂ p₁)) eL.inv)) =
      C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eL.inv) (C.assoc₁ eR.to p₂ p₁)))
        (C.vcomp (C.hcomp (C.hcomp Φ_top (C.id₂ p₁)) (C.id₂ eL.inv))
          (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ q₂) Φ_bot) (C.id₂ eL.inv))
              (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                (C.vcomp (C.hcomp (C.id₂ (C.comp₁ q₂ q₁)) eL.εInv)
                  (C.eqToHom₂ (C.comp₁_id (C.comp₁ q₂ q₁)).symm)))))) := by
    -- Step 2: Slide `Ubot` past `Φ_top`
    have hU1 :
        C.hcomp (C.id₂ eR.to) (C.hcomp (C.id₂ p₂) Ubot) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to p₂ (C.comp₁ p₁ eL.inv)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR.to p₂)) Ubot)
            (C.eqToHom₂ (C.assoc₁ eR.to p₂ (C.comp₁ eM.inv q₁)).symm)) := by
      rw [← C.hcomp_id eR.to p₂]
      have h0 := s2_assoc_nat C (C.id₂ eR.to) (C.id₂ p₂) Ubot
      have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eR.to p₂ (C.comp₁ eM.inv q₁)).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
      exact h1.symm
    have hP1 :
        C.hcomp (C.hcomp Φ_top (C.id₂ eM.inv)) (C.id₂ q₁) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to p₂) eM.inv q₁).symm)
          (C.vcomp (C.hcomp Φ_top (C.id₂ (C.comp₁ eM.inv q₁)))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ q₂ eM.to) eM.inv q₁))) := by
      have h0 := s2_assoc_nat C Φ_top (C.id₂ eM.inv) (C.id₂ q₁)
      rw [C.hcomp_id eM.inv q₁] at h0
      have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to p₂) eM.inv q₁).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
      exact h1
    rw [hU1, hP1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR.to p₂)) Ubot) (C.hcomp Φ_top (C.id₂ (C.comp₁ eM.inv q₁))),
        ← s2_interchange_LR C Φ_top Ubot]
    simp only [C.vcomp_assoc]
    -- Match `Φ_top * id₂ p₁ * id₂ eL.inv` at the top!
    have hPhiTop :
        C.hcomp Φ_top (C.id₂ (C.comp₁ p₁ eL.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR.to p₂) p₁ eL.inv))
          (C.vcomp (C.hcomp (C.hcomp Φ_top (C.id₂ p₁)) (C.id₂ eL.inv))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ q₂ eM.to) p₁ eL.inv).symm)) := by
      rw [← C.hcomp_id p₁ eL.inv]
      have h0 := s2_assoc_nat C Φ_top (C.id₂ p₁) (C.id₂ eL.inv)
      have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.comp₁ q₂ eM.to) p₁ eL.inv).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
      exact h1.symm
    rw [hPhiTop]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Step 3: Pull `id₂ q₂` out and cancel `eM.ηInv` with `eM.εInv` via `eM.triangle_left_inv`!
    have hQ1 :
        C.hcomp (C.id₂ (C.comp₁ q₂ eM.to)) Ubot =
        C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ eM.to (C.comp₁ p₁ eL.inv)).symm)
          (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eM.to) Ubot))
            (C.eqToHom₂ (C.assoc₁ q₂ eM.to (C.comp₁ eM.inv q₁)))) := by
      rw [← C.hcomp_id q₂ eM.to]
      have h0 := s2_assoc_nat C (C.id₂ q₂) (C.id₂ eM.to) Ubot
      have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ eM.to (C.comp₁ p₁ eL.inv)).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
      exact h1
    have hQ2 :
        C.hcomp (C.hcomp (C.id₂ q₂) eM.εInv) (C.id₂ q₁) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ (C.comp₁ eM.to eM.inv) q₁).symm)
          (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp eM.εInv (C.id₂ q₁)))
            (C.eqToHom₂ (C.assoc₁ q₂ (C.id₁ y') q₁))) := by
      have h0 := s2_assoc_nat C (C.id₂ q₂) eM.εInv (C.id₂ q₁)
      have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ (C.comp₁ eM.to eM.inv) q₁).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
      exact h1
    rw [hQ1, hQ2]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Cancel `eM` inside `id₂ q₂`:
    have hCancelM :
        C.vcomp (C.hcomp (C.id₂ eM.to) Ubot)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eM.to eM.inv q₁))
            (C.vcomp (C.hcomp eM.εInv (C.id₂ q₁))
              (C.eqToHom₂ (C.id_comp₁ q₁).symm))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ eM.to p₁ eL.inv))
          (C.vcomp (C.hcomp Φ_bot (C.id₂ eL.inv))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ q₁ eL.to eL.inv).symm)
              (C.vcomp (C.hcomp (C.id₂ q₁) eL.εInv)
                (C.eqToHom₂ (C.comp₁_id q₁).symm)))) := by
      let B : C.Hom2 q₁ (C.comp₁ (C.comp₁ eM.to p₁) eL.inv) :=
        C.vcomp (C.hcomp Φ_bot (C.id₂ eL.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ q₁ eL.to eL.inv).symm)
            (C.vcomp (C.hcomp (C.id₂ q₁) eL.εInv)
              (C.eqToHom₂ (C.comp₁_id q₁).symm)))
      have hUbot_eq :
          Ubot =
          C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p₁ eL.inv)))
            (C.vcomp (C.hcomp eM.ηInv (C.id₂ (C.comp₁ p₁ eL.inv)))
              (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ eM.inv) (C.assoc₁ eM.to p₁ eL.inv)).trans
                  (C.assoc₁ eM.inv eM.to (C.comp₁ p₁ eL.inv)).symm))
                (C.hcomp (C.id₂ eM.inv) B))) := by
        dsimp only [Ubot, s2UnmateNat, B]
        simp only [s2_hcomp_vcomp_right, C.vcomp_assoc]
      rw [hUbot_eq]
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
      have hA1 :
          C.hcomp (C.id₂ eM.to) (C.hcomp eM.ηInv (C.id₂ (C.comp₁ p₁ eL.inv))) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ eM.to (C.id₁ x') (C.comp₁ p₁ eL.inv)))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ eM.to) eM.ηInv) (C.id₂ (C.comp₁ p₁ eL.inv)))
              (C.eqToHom₂ (C.assoc₁ eM.to (C.comp₁ eM.inv eM.to) (C.comp₁ p₁ eL.inv)).symm)) := by
        have h0 := s2_assoc_nat C (C.id₂ eM.to) eM.ηInv (C.id₂ (C.comp₁ p₁ eL.inv))
        have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eM.to (C.comp₁ eM.inv eM.to) (C.comp₁ p₁ eL.inv)).symm)) h0
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
        exact h1.symm
      have hA2 :
          C.hcomp (C.id₂ eM.to) (C.hcomp (C.id₂ eM.inv) B) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ eM.to eM.inv (C.comp₁ (C.comp₁ eM.to p₁) eL.inv)))
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eM.to eM.inv)) B)
              (C.eqToHom₂ (C.assoc₁ eM.to eM.inv q₁).symm)) := by
        rw [← C.hcomp_id eM.to eM.inv]
        have h0 := s2_assoc_nat C (C.id₂ eM.to) (C.id₂ eM.inv) B
        have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ eM.to eM.inv q₁).symm)) h0
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
        exact h1.symm
      rw [hA1, hA2]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eM.to eM.inv)) B) (C.hcomp eM.εInv (C.id₂ q₁)),
          ← s2_interchange_LR C eM.εInv B]
      simp only [C.vcomp_assoc]
      have hStrip :
          C.hcomp (C.id₂ (C.id₁ y')) B =
          C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ eM.to p₁) eL.inv)).symm)
            (C.vcomp B (C.eqToHom₂ (C.id_comp₁ q₁))) := by
        have h0 := C.id_hcomp B
        have h1 := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ eM.to p₁) eL.inv)).symm)) h0
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1
        exact h1
      have hEps :
          C.hcomp eM.εInv (C.id₂ (C.comp₁ (C.comp₁ eM.to p₁) eL.inv)) =
          C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp eM.εInv (C.id₂ eM.to)) (C.id₂ (C.comp₁ p₁ eL.inv)))
              (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
        have h0 := C.hcomp_eqToHom₂_right_comm eM.εInv (C.assoc₁ eM.to p₁ eL.inv)
        have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eM.to eM.inv)) (C.assoc₁ eM.to p₁ eL.inv).symm))) h0
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
        rw [h0', ← C.hcomp_id eM.to (C.comp₁ p₁ eL.inv)]
        have hB := s2_assoc_nat C eM.εInv (C.id₂ eM.to) (C.id₂ (C.comp₁ p₁ eL.inv))
        have hB1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.id₁ y') eM.to (C.comp₁ p₁ eL.inv)).symm)) hB
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1
        rw [← hB1]
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      rw [hStrip, hEps]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      have hTri := congrArg (fun w => C.hcomp w (C.id₂ (C.comp₁ p₁ eL.inv))) eM.triangle_left_inv
      rw [C.hcomp_id eM.to (C.comp₁ p₁ eL.inv)] at hTri
      simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc,
        Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTri
      have hTri' := congrArg (fun w => C.vcomp w (C.vcomp (C.eqToHom₂ (C.assoc₁ eM.to p₁ eL.inv)) B)) hTri
      rw [C.id_vcomp] at hTri'
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hTri' ⊢
      rw [hTri']
    have hCancelMW := congrArg (C.hcomp (C.id₂ q₂)) hCancelM
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at hCancelMW
    rw [hCancelMW]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hF1 :
        C.hcomp (C.id₂ q₂) (C.hcomp Φ_bot (C.id₂ eL.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ (C.comp₁ eM.to p₁) eL.inv))
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ q₂) Φ_bot) (C.id₂ eL.inv))
            (C.eqToHom₂ (C.assoc₁ q₂ (C.comp₁ q₁ eL.to) eL.inv).symm)) := by
      have h0 := s2_assoc_nat C (C.id₂ q₂) Φ_bot (C.id₂ eL.inv)
      have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ q₂ (C.comp₁ q₁ eL.to) eL.inv).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
      exact h1.symm
    have hF2 :
        C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ q₁) eL.εInv) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ q₂ q₁ (C.comp₁ eL.to eL.inv)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ q₂ q₁)) eL.εInv)
            (C.eqToHom₂ (C.assoc₁ q₂ q₁ (C.id₁ y)).symm)) := by
      rw [← C.hcomp_id q₂ q₁]
      have h0 := s2_assoc_nat C (C.id₂ q₂) (C.id₂ q₁) eL.εInv
      have h1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ q₂ q₁ (C.id₁ y)).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h1
      exact h1.symm
    rw [hF1, hF2]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have hInnerW := congrArg (C.hcomp (C.id₂ eR.inv)) hInner
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hInnerW
  have hFin := congrArg (fun w =>
    C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ p₂ p₁) eL.inv)))
      (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ (C.comp₁ p₂ p₁) eL.inv)))
        (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ eR.inv) (C.assoc₁ eR.to (C.comp₁ p₂ p₁) eL.inv)).trans
            (C.assoc₁ eR.inv eR.to (C.comp₁ (C.comp₁ p₂ p₁) eL.inv)).symm))
          w))) hInnerW
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hFin
  exact hFin

/-- Horizontal pasting of two naturality 2-cells `Φ₁ : m • e₁.to ⇛ d₁.to • p`
and `Φ₂ : q • e₂.to ⇛ d₂.to • m`. -/
def s2HPaste {C : Strict2Cat} {x y z x' y' z' : C.Obj}
    (e₁ : S2Equiv C x y) (e₂ : S2Equiv C y z)
    (d₁ : S2Equiv C x' y') (d₂ : S2Equiv C y' z')
    {p : C.Hom x x'} {m : C.Hom y y'} {q : C.Hom z z'}
    (Φ₁ : C.Hom2 (C.comp₁ m e₁.to) (C.comp₁ d₁.to p))
    (Φ₂ : C.Hom2 (C.comp₁ q e₂.to) (C.comp₁ d₂.to m)) :
    C.Hom2 (C.comp₁ q (e₂.comp e₁).to) (C.comp₁ (d₂.comp d₁).to p) :=
  C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to d₁.to p).symm)
    (C.vcomp (C.hcomp (C.id₂ d₂.to) Φ₁)
      (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to m e₁.to))
        (C.vcomp (C.hcomp Φ₂ (C.id₂ e₁.to))
          (C.eqToHom₂ (C.assoc₁ q e₂.to e₁.to).symm))))

theorem s2UnmateNat_hpaste {C : Strict2Cat} {x y z x' y' z' : C.Obj}
    (e₁ : S2Equiv C x y) (e₂ : S2Equiv C y z)
    (d₁ : S2Equiv C x' y') (d₂ : S2Equiv C y' z')
    {p : C.Hom x x'} {m : C.Hom y y'} {q : C.Hom z z'}
    (Φ₁ : C.Hom2 (C.comp₁ m e₁.to) (C.comp₁ d₁.to p))
    (Φ₂ : C.Hom2 (C.comp₁ q e₂.to) (C.comp₁ d₂.to m)) :
    s2UnmateNat (e₂.comp e₁) (d₂.comp d₁) (s2HPaste e₁ e₂ d₁ d₂ Φ₁ Φ₂) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ p e₁.inv e₂.inv))
        (C.vcomp (C.hcomp (s2UnmateNat e₁ d₁ Φ₁) (C.id₂ e₂.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv m e₂.inv).symm)
            (C.vcomp (C.hcomp (C.id₂ d₁.inv) (s2UnmateNat e₂ d₂ Φ₂))
              (C.eqToHom₂ (C.assoc₁ d₁.inv d₂.inv q))))) := by
  symm
  unfold s2UnmateNat s2HPaste
  dsimp only [S2Equiv.comp]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  -- Move `d₁.ηInv` on the LHS to match the RHS
  have h1 :
      C.hcomp (C.hcomp d₁.ηInv (C.id₂ (C.comp₁ p e₁.inv))) (C.id₂ e₂.inv) =
      C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ (C.id₁ x')) (C.assoc₁ p e₁.inv e₂.inv).symm).trans
            (C.assoc₁ (C.id₁ x') (C.comp₁ p e₁.inv) e₂.inv).symm))
        (C.vcomp (C.hcomp d₁.ηInv (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))))
          (C.eqToHom₂ ((C.assoc₁ (C.comp₁ d₁.inv d₁.to) (C.comp₁ p e₁.inv) e₂.inv).trans
            (congrArg (C.comp₁ (C.comp₁ d₁.inv d₁.to)) (C.assoc₁ p e₁.inv e₂.inv))))) := by
    have hA := s2_assoc_nat C d₁.ηInv (C.id₂ (C.comp₁ p e₁.inv)) (C.id₂ e₂.inv)
    rw [C.hcomp_id (C.comp₁ p e₁.inv) e₂.inv] at hA
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ x') (C.comp₁ p e₁.inv) e₂.inv).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    rw [hA1]
    have hB := C.hcomp_eqToHom₂_right_comm d₁.ηInv (C.assoc₁ p e₁.inv e₂.inv)
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x')) (C.assoc₁ p e₁.inv e₂.inv).symm))) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    rw [hB1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have h2 :
      C.hcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp Φ₁ (C.id₂ e₁.inv))) (C.id₂ e₂.inv) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.comp₁ d₁.to p) e₁.inv) e₂.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv)))
          (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.comp₁ m e₁.to) e₁.inv) e₂.inv))) := by
    have h0 := s2_assoc_nat C (C.id₂ d₁.inv) (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv)
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.comp₁ d₁.to p) e₁.inv) e₂.inv).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  have h3 :
      C.hcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp (C.id₂ m) e₁.εInv)) (C.id₂ e₂.inv) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ m (C.comp₁ e₁.to e₁.inv)) e₂.inv).symm)
        (C.vcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv)))
          (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ m (C.id₁ y)) e₂.inv))) := by
    have h0 := s2_assoc_nat C (C.id₂ d₁.inv) (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv)
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ m (C.comp₁ e₁.to e₁.inv)) e₂.inv).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  -- On the RHS, pull `id₂ d₁.inv` out of `d₂.ηInv`, `Φ₁`, `Φ₂`, `e₁.εInv`, `e₂.εInv`:
  have hR1 :
      C.hcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp d₂.ηInv (C.id₂ d₁.to))) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.id₁ y') d₁.to) (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).symm)
        (C.vcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp (C.hcomp d₂.ηInv (C.id₂ d₁.to)) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv)))))
          (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.comp₁ d₂.inv d₂.to) d₁.to) (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))))) := by
    have h0 := s2_assoc_nat C (C.id₂ d₁.inv) (C.hcomp d₂.ηInv (C.id₂ d₁.to)) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv)))
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv (C.comp₁ (C.id₁ y') d₁.to) (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  have hR2 :
      ∀ {w₁ w₂ : C.Hom z z'} (Ψ : C.Hom2 w₁ w₂),
      C.hcomp (C.id₂ (C.comp₁ d₁.inv d₂.inv)) Ψ =
      C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv d₂.inv w₂).symm)
        (C.vcomp (C.hcomp (C.id₂ d₁.inv) (C.hcomp (C.id₂ d₂.inv) Ψ))
          (C.eqToHom₂ (C.assoc₁ d₁.inv d₂.inv w₁))) := by
    intro w₁ w₂ Ψ
    rw [← C.hcomp_id d₁.inv d₂.inv]
    have h0 := s2_assoc_nat C (C.id₂ d₁.inv) (C.id₂ d₂.inv) Ψ
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.inv d₂.inv w₂).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  rw [h1, h2, h3, hR1]
  repeat rw [hR2]
  simp only [s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  -- Now both sides start with `eqToHom₂ _ ∘ (d₁.ηInv * id₂ _) ∘ eqToHom₂ _ ∘ (id₂ d₁.inv * _)`!
  -- Prove the equality inside `id₂ d₁.inv`:
  have hMid :
      (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
        (C.vcomp (C.hcomp (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv))
          (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv))
              (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁, C.id_comp₁, C.comp₁_id]))
                (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ m e₂.inv)))
                  (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                    (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp Φ₂ (C.id₂ e₂.inv)))
                      (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ q e₂.to e₂.inv).symm))
                        (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ q) e₂.εInv))
                          (C.eqToHom₂ (congrArg (C.comp₁ d₂.inv) (C.comp₁_id q).symm))))))))))) :
        C.Hom2 (C.comp₁ d₂.inv q) (C.comp₁ d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv)))) =
      C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁, C.id_comp₁]))
        (C.vcomp (C.hcomp (C.hcomp d₂.ηInv (C.id₂ d₁.to)) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))))
          (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.hcomp (C.id₂ d₂.to) Φ₁) (C.id₂ (C.comp₁ e₁.inv e₂.inv))))
              (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.hcomp Φ₂ (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv e₂.inv))))
                  (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                    (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ q) (C.hcomp (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv)))))
                      (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁, C.id_comp₁]))
                        (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ q) e₂.εInv))
                          (C.eqToHom₂ (congrArg (C.comp₁ d₂.inv) (C.comp₁_id q).symm))))))))))) := by
    -- Let `F1 := (Φ₁ * id₂ e₁.inv ∘ id₂ m * e₁.εInv) * id₂ e₂.inv : m • e₂.inv ⇛ (d₁.to • p) • (e₁.inv • e₂.inv)`
    let F1 : C.Hom2 (C.comp₁ m e₂.inv) (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv)) :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₁.to p) e₁.inv e₂.inv))
        (C.vcomp (C.hcomp (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv))
          (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w e₂.inv) (C.assoc₁ m e₁.to e₁.inv).symm))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv))
              (C.eqToHom₂ (congrArg (fun w => C.comp₁ w e₂.inv) (C.comp₁_id m).symm)))))
    -- Slide `d₂.ηInv` past `F1`:
    have hSlideEta :
        C.vcomp F1 (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ m e₂.inv)))
          (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ m e₂.inv)))) =
        C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))))
          (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))))
            (C.hcomp (C.id₂ (C.comp₁ d₂.inv d₂.to)) F1)) := by
      have h0 := C.id_hcomp F1
      have h1' := congrArg (fun w => C.vcomp w (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ m e₂.inv)))) h0
      rw [C.vcomp_assoc, ← s2_interchange_LR C d₂.ηInv F1] at h1'
      simp only [C.vcomp_assoc] at h1' ⊢
      exact h1'.symm
    have hLhsEq :
        C.vcomp (C.eqToHom₂ ((C.assoc₁ (C.comp₁ d₁.to p) e₁.inv e₂.inv).trans (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv))))
          (C.vcomp (C.hcomp (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv))
            (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w e₂.inv) (C.assoc₁ m e₁.to e₁.inv).symm))
              (C.vcomp (C.hcomp (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv))
                (C.vcomp (C.eqToHom₂ ((C.id_comp₁ (C.comp₁ m e₂.inv)).trans (congrArg (fun w => C.comp₁ w e₂.inv) (C.comp₁_id m).symm)))
                  (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ m e₂.inv))))))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv)))
          (C.vcomp F1 (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ m e₂.inv)))
            (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ m e₂.inv))))) := by
      dsimp only [F1]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hLhsStep := congrArg (fun w => C.vcomp w
      (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
        (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp Φ₂ (C.id₂ e₂.inv)))
          (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ q e₂.to e₂.inv).symm))
            (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ q) e₂.εInv))
              (C.eqToHom₂ (congrArg (C.comp₁ d₂.inv) (C.comp₁_id q).symm))))))) (hLhsEq.trans (congrArg (C.vcomp _) hSlideEta))
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hLhsStep
    rw [hLhsStep]
    -- Match `d₂.ηInv` at top of both sides!
    have hEtaTop :
        C.hcomp (C.hcomp d₂.ηInv (C.id₂ d₁.to)) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))) =
        C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ (C.id₁ y')) (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv))).trans
              (C.assoc₁ (C.id₁ y') d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).symm))
          (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))))
            (C.eqToHom₂ ((C.assoc₁ (C.comp₁ d₂.inv d₂.to) d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).trans
              (congrArg (C.comp₁ (C.comp₁ d₂.inv d₂.to)) (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv)).symm)))) := by
      have hA := s2_assoc_nat C d₂.ηInv (C.id₂ d₁.to) (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv)))
      rw [C.hcomp_id d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))] at hA
      have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y') d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).symm)) hA
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
      rw [hA1]
      have hB := C.hcomp_eqToHom₂_right_comm d₂.ηInv (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv)).symm
      have hB1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ y')) (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv))))) hB
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
      rw [hB1]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rw [hEtaTop]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Pull `id₂ d₂.inv` out of `F1`!
    have hPullF1 :
        C.hcomp (C.id₂ (C.comp₁ d₂.inv d₂.to)) F1 =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))).symm)
          (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ d₂.to) F1))
            (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ m e₂.inv)))) := by
      rw [← C.hcomp_id d₂.inv d₂.to]
      have h0 := s2_assoc_nat C (C.id₂ d₂.inv) (C.id₂ d₂.to) F1
      have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))).symm)) h0
      rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
      exact h1'
    rw [hPullF1]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    -- Now strip `id₂ d₂.inv`! Inside `id₂ d₂.inv`, slide `e₁.εInv * id₂ e₂.inv` past `Φ₂ * id₂ e₂.inv`!
    have hBot :
        (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
          (C.vcomp (C.hcomp (C.id₂ d₂.to) F1)
            (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to m e₂.inv))
              (C.hcomp Φ₂ (C.id₂ e₂.inv)))) :
          C.Hom2 (C.comp₁ (C.comp₁ q e₂.to) e₂.inv) (C.comp₁ (C.comp₁ d₂.to (C.comp₁ d₁.to p)) (C.comp₁ e₁.inv e₂.inv))) =
        C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) Φ₁) (C.id₂ (C.comp₁ e₁.inv e₂.inv)))
          (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp Φ₂ (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv e₂.inv)))
              (C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
                (C.vcomp (C.hcomp (C.id₂ q) (C.hcomp (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv))))
                  (C.eqToHom₂ (by simp only [C.assoc₁, C.id_comp₁])))))) := by
      dsimp only [F1]
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
      have hB1 :
          C.hcomp (C.id₂ d₂.to) (C.hcomp (C.hcomp Φ₁ (C.id₂ e₁.inv)) (C.id₂ e₂.inv)) =
          C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) Φ₁) (C.id₂ (C.comp₁ e₁.inv e₂.inv)))
              (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
        have hA := s2_assoc_nat C Φ₁ (C.id₂ e₁.inv) (C.id₂ e₂.inv)
        rw [C.hcomp_id e₁.inv e₂.inv] at hA
        have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₁.to p) e₁.inv e₂.inv).symm)) hA
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
        rw [hA1]
        simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
        have hB := s2_assoc_nat C (C.id₂ d₂.to) Φ₁ (C.id₂ (C.comp₁ e₁.inv e₂.inv))
        have hB1' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ m e₁.to) (C.comp₁ e₁.inv e₂.inv)).symm)) hB
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1'
        rw [← hB1']
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      have hB2 :
          C.hcomp (C.id₂ d₂.to) (C.hcomp (C.hcomp (C.id₂ m) e₁.εInv) (C.id₂ e₂.inv)) =
          C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to m)) (C.hcomp e₁.εInv (C.id₂ e₂.inv)))
              (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
        have hA := s2_assoc_nat C (C.id₂ m) e₁.εInv (C.id₂ e₂.inv)
        have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ e₁.to e₁.inv) e₂.inv).symm)) hA
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
        rw [hA1]
        simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
        rw [← C.hcomp_id d₂.to m]
        have hB := s2_assoc_nat C (C.id₂ d₂.to) (C.id₂ m) (C.hcomp e₁.εInv (C.id₂ e₂.inv))
        have hB1' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ d₂.to m (C.comp₁ (C.id₁ y) e₂.inv)).symm)) hB
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hB1'
        rw [← hB1']
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      have hB3 :
          C.hcomp Φ₂ (C.id₂ e₂.inv) =
          C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d₂.to m)) (C.id_comp₁ e₂.inv)))
            (C.vcomp (C.hcomp Φ₂ (C.id₂ (C.comp₁ (C.id₁ y) e₂.inv)))
              (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ q e₂.to)) (C.id_comp₁ e₂.inv)).symm)) := by
        have h0 := C.hcomp_eqToHom₂_right_comm Φ₂ (C.id_comp₁ e₂.inv).symm
        have h1' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d₂.to m)) (C.id_comp₁ e₂.inv)))) h0
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
        exact h1'
      rw [hB1, hB2, hB3]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to m)) (C.hcomp e₁.εInv (C.id₂ e₂.inv)))
            (C.hcomp Φ₂ (C.id₂ (C.comp₁ (C.id₁ y) e₂.inv))),
          ← s2_interchange_LR C Φ₂ (C.hcomp e₁.εInv (C.id₂ e₂.inv))]
      simp only [C.vcomp_assoc]
      have hC1 :
          C.hcomp Φ₂ (C.id₂ (C.comp₁ (C.comp₁ e₁.to e₁.inv) e₂.inv)) =
          C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
            (C.vcomp (C.hcomp (C.hcomp Φ₂ (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv e₂.inv)))
              (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
        have h0 := C.hcomp_eqToHom₂_right_comm Φ₂ (C.assoc₁ e₁.to e₁.inv e₂.inv)
        have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ d₂.to m)) (C.assoc₁ e₁.to e₁.inv e₂.inv).symm))) h0
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
        rw [h0', ← C.hcomp_id e₁.to (C.comp₁ e₁.inv e₂.inv)]
        have hA := s2_assoc_nat C Φ₂ (C.id₂ e₁.to) (C.id₂ (C.comp₁ e₁.inv e₂.inv))
        have hA1 := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ (C.comp₁ q e₂.to) e₁.to (C.comp₁ e₁.inv e₂.inv)).symm)) hA
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hA1
        rw [← hA1]
        simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
      have hC2 :
          C.hcomp (C.id₂ (C.comp₁ q e₂.to)) (C.hcomp e₁.εInv (C.id₂ e₂.inv)) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ q e₂.to (C.comp₁ (C.comp₁ e₁.to e₁.inv) e₂.inv)).symm)
            (C.vcomp (C.hcomp (C.id₂ q) (C.hcomp (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv))))
              (C.eqToHom₂ (C.assoc₁ q e₂.to (C.comp₁ (C.id₁ y) e₂.inv)))) := by
        rw [← C.hcomp_id q e₂.to]
        have hA := s2_assoc_nat C (C.id₂ q) (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv))
        have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ q e₂.to (C.comp₁ (C.comp₁ e₁.to e₁.inv) e₂.inv)).symm)) hA
        rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
        exact hA1
      rw [hC1, hC2]
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
    have hBotW := congrArg (C.hcomp (C.id₂ d₂.inv)) hBot
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at hBotW
    have hBotW' := congrArg (fun w =>
      C.vcomp (C.eqToHom₂ ((C.id_comp₁ (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))).trans
          (C.assoc₁ d₁.to p (C.comp₁ e₁.inv e₂.inv))))
        (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))))
          (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ d₂.inv) (C.assoc₁ d₂.to (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))).trans
              (C.assoc₁ d₂.inv d₂.to (C.comp₁ (C.comp₁ d₁.to p) (C.comp₁ e₁.inv e₂.inv))).symm))
            (C.vcomp w (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ d₂.inv) (C.assoc₁ q e₂.to e₂.inv).symm))
              (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ q) e₂.εInv))
                (C.eqToHom₂ (congrArg (C.comp₁ d₂.inv) (C.comp₁_id q).symm)))))))) hBotW
    simp only [s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hBotW' ⊢
    exact hBotW'
  have hMidW := congrArg (C.hcomp (C.id₂ d₁.inv)) hMid
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc] at hMidW
  have hMidW' := congrArg (fun w =>
    C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))))
      (C.vcomp (C.hcomp d₁.ηInv (C.id₂ (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))))
        (C.vcomp (C.eqToHom₂ ((C.assoc₁ d₁.inv d₁.to (C.comp₁ p (C.comp₁ e₁.inv e₂.inv))).symm))
          (C.vcomp w (C.eqToHom₂ (C.assoc₁ d₁.inv d₂.inv q)))))) hMidW
  simp only [s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at hMidW' ⊢
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [C.vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
  exact hMidW'

/-- `s2UnmateNat` commutes with Gray right-whiskering `G.whiskerR₃ _ f`. -/
theorem s2UnmateNat_whiskerR_gray {G : GrayCategory} {a b c : G.Obj}
    {x x' y z : G.Hom₁ b c}
    (eL : S2Equiv (G.hom b c) x y) (eR : S2Equiv (G.hom b c) x' z)
    {p : G.Hom₂ x x'} {q : G.Hom₂ y z}
    (Φ : G.Hom₃ ((G.hom b c).comp₁ q eL.to) ((G.hom b c).comp₁ eR.to p))
    (f : G.Hom₁ a b) :
    s2UnmateNat (eL.whiskerR_gray f) (eR.whiskerR_gray f)
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp eR.to p f))
          ((G.hom a c).vcomp (G.whiskerR₃ Φ f)
            ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp q eL.to f).symm))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp p eL.inv f))
        ((G.hom a c).vcomp (G.whiskerR₃ (s2UnmateNat eL eR Φ) f)
          ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp eR.inv q f).symm)) := by
  have hWRh : ∀ {u v w : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ v w} {α₁ α₂ : G.Hom₂ u v}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerR₃ ((G.hom b c).hcomp Ψ Χ) f =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Χ f))
            ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerR₃_hcomp Ψ Χ f
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  unfold s2UnmateNat
  dsimp only [S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, hWRh, G.whiskerR₃_id]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc]
  have hEtaR :
      (G.hom a c).hcomp (G.whiskerR₃ eR.ηInv f)
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ p f) (G.whiskerR₂ eL.inv f))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerR₂_comp p eL.inv f)))
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ eR.ηInv f)
            ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).comp₁ p eL.inv) f)))
          ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerR₂_comp p eL.inv f).symm))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm (G.whiskerR₃ eR.ηInv f) (G.whiskerR₂_comp p eL.inv f).symm
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerR₂_comp p eL.inv f)))) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  erw [hEtaR]
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [s2_eqToHom₂_hcomp_id_right]
  repeat erw [(G.hom a c).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- `s2UnmateNat` commutes with Gray left-whiskering `G.whiskerL₃ k _`. -/
theorem s2UnmateNat_whiskerL_gray {G : GrayCategory} {a b c : G.Obj}
    (k : G.Hom₁ b c) {x x' y z : G.Hom₁ a b}
    (eL : S2Equiv (G.hom a b) x y) (eR : S2Equiv (G.hom a b) x' z)
    {p : G.Hom₂ x x'} {q : G.Hom₂ y z}
    (Φ : G.Hom₃ ((G.hom a b).comp₁ q eL.to) ((G.hom a b).comp₁ eR.to p)) :
    s2UnmateNat (eL.whiskerL_gray k) (eR.whiskerL_gray k)
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k eR.to p))
          ((G.hom a c).vcomp (G.whiskerL₃ k Φ)
            ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k q eL.to).symm))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k p eL.inv))
        ((G.hom a c).vcomp (G.whiskerL₃ k (s2UnmateNat eL eR Φ))
          ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k eR.inv q).symm)) := by
  have hWLh : ∀ {u v w : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ v w} {α₁ α₂ : G.Hom₂ u v}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerL₃ k ((G.hom a b).hcomp Ψ Χ) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₂ α₂).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ k Ψ) (G.whiskerL₃ k Χ))
            ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₁ α₁))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerL₃_hcomp k Ψ Χ
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  unfold s2UnmateNat
  dsimp only [S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, hWLh, G.whiskerL₃_id]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc]
  have hEtaL :
      (G.hom a c).hcomp (G.whiskerL₃ k eR.ηInv)
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ k p) (G.whiskerL₂ k eL.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerL₂_comp k p eL.inv)))
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ k eR.ηInv)
            ((G.hom a c).id₂ (G.whiskerL₂ k ((G.hom a b).comp₁ p eL.inv))))
          ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerL₂_comp k p eL.inv).symm))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm (G.whiskerL₃ k eR.ηInv) (G.whiskerL₂_comp k p eL.inv).symm
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) (G.whiskerL₂_comp k p eL.inv)))) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  erw [hEtaL]
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [s2_eqToHom₂_hcomp_id_right]
  repeat erw [(G.hom a c).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-! ### Gray `eqToHom₂` Helpers for `GrayCategory.toGPSTricategory` -/

theorem gray_muHom_isEqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    ∃ h, G.toGPSTricategory.muHom g f = (G.hom a c).eqToHom₂ h :=
  ⟨_, rfl⟩

theorem gray_pentHom_isEqToHom₂ (G : GrayCategory) {a b c d e : G.Obj}
    (k : G.Hom₁ d e) (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    ∃ h', G.toGPSTricategory.pentHom k h g f = (G.hom a e).eqToHom₂ h' :=
  ⟨_, rfl⟩

end S2AdjEquivCalculus


end TriDHTT
