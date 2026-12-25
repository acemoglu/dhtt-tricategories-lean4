import TriDHTT.Coherence.GPSCoherenceFwdWNat2

set_option autoImplicit false

namespace TriDHTT

/-!
# GPS Coherence: Pure Gray-Category Mate Calculus

This module implements the pure `Strict2Cat` / `GrayCategory` mate calculus
used to lift invertible forward coherence modifications `(ωFwd, γFwd, δFwd)`
and their naturality laws along internal adjoint equivalences (`stBinComp`,
`stLeftUnit`) without unfolding `.inv`.
-/

section Strict2CatMateCalculus

/-! ### Basic `Strict2Cat` 2-cell coherence helpers -/

private theorem mate_eqToHom₂_symm_left (C : Strict2Cat) {a b : C.Obj} {f g : C.Hom a b}
    (p : f = g) :
    C.vcomp (C.eqToHom₂ p.symm) (C.eqToHom₂ p) = C.id₂ f := by
  subst p
  simp [C.id_vcomp]

private theorem mate_eqToHom₂_symm_right (C : Strict2Cat) {a b : C.Obj} {f g : C.Hom a b}
    (p : f = g) :
    C.vcomp (C.eqToHom₂ p) (C.eqToHom₂ p.symm) = C.id₂ g := by
  subst p
  simp [C.id_vcomp]

theorem s2_eqToHom₂_vcomp (C : Strict2Cat) {a b : C.Obj} {f g h : C.Hom a b}
    (p : f = g) (q : g = h) :
    C.vcomp (C.eqToHom₂ q) (C.eqToHom₂ p) = C.eqToHom₂ (p.trans q) := by
  subst p; subst q; exact C.id_vcomp _

theorem s2_eqToHom₂_hcomp (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b} (pg : g₁ = g₂) (pf : f₁ = f₂) :
    C.hcomp (C.eqToHom₂ pg) (C.eqToHom₂ pf) = C.eqToHom₂ (congr (congrArg C.comp₁ pg) pf) := by
  subst pg; subst pf; exact C.hcomp_id g₁ f₁

theorem s2_eqToHom₂_hcomp_id_left (C : Strict2Cat) {a b c : C.Obj}
    (g : C.Hom b c) {f₁ f₂ : C.Hom a b} (pf : f₁ = f₂) :
    C.hcomp (C.id₂ g) (C.eqToHom₂ pf) = C.eqToHom₂ (congrArg (C.comp₁ g) pf) := by
  subst pf; exact C.hcomp_id g f₁

theorem s2_eqToHom₂_hcomp_id_right (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} (pg : g₁ = g₂) (f : C.Hom a b) :
    C.hcomp (C.eqToHom₂ pg) (C.id₂ f) = C.eqToHom₂ (congrArg (fun x => C.comp₁ x f) pg) := by
  subst pg; exact C.hcomp_id g₁ f

theorem s2_hcomp_vcomp_left (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ g₃ : C.Hom b c} {f : C.Hom a b}
    (β₂ : C.Hom2 g₂ g₃) (β₁ : C.Hom2 g₁ g₂) :
    C.hcomp (C.vcomp β₂ β₁) (C.id₂ f) =
      C.vcomp (C.hcomp β₂ (C.id₂ f)) (C.hcomp β₁ (C.id₂ f)) := by
  rw [C.interchange, C.id_vcomp]

theorem s2_hcomp_vcomp_right (C : Strict2Cat) {a b c : C.Obj}
    {g : C.Hom b c} {f₁ f₂ f₃ : C.Hom a b}
    (α₂ : C.Hom2 f₂ f₃) (α₁ : C.Hom2 f₁ f₂) :
    C.hcomp (C.id₂ g) (C.vcomp α₂ α₁) =
      C.vcomp (C.hcomp (C.id₂ g) α₂) (C.hcomp (C.id₂ g) α₁) := by
  rw [C.interchange, C.id_vcomp]

theorem s2_interchange_LR (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.hcomp β (C.id₂ f₂)) (C.hcomp (C.id₂ g₁) α) =
      C.vcomp (C.hcomp (C.id₂ g₂) α) (C.hcomp β (C.id₂ f₁)) := by
  rw [C.interchange, C.interchange, C.vcomp_id, C.id_vcomp, C.id_vcomp, C.vcomp_id]

theorem s2_id_comp_nat (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ f₂)) (C.hcomp (C.id₂ (C.id₁ b)) α) =
      C.vcomp α (C.eqToHom₂ (C.id_comp₁ f₁)) :=
  C.id_hcomp α

theorem s2_id_comp_symm_nat (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ f₂).symm) α =
      C.vcomp (C.hcomp (C.id₂ (C.id₁ b)) α) (C.eqToHom₂ (C.id_comp₁ f₁).symm) := by
  have h := congrArg (fun x => C.vcomp (C.eqToHom₂ (C.id_comp₁ f₂).symm)
    (C.vcomp x (C.eqToHom₂ (C.id_comp₁ f₁).symm))) (C.id_hcomp α)
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ f₂).symm) (C.eqToHom₂ (C.id_comp₁ f₂)),
      mate_eqToHom₂_symm_left, C.id_vcomp,
      mate_eqToHom₂_symm_right, C.vcomp_id] at h
  exact h.symm

theorem s2_comp_id_nat (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.comp₁_id f₂)) (C.hcomp α (C.id₂ (C.id₁ a))) =
      C.vcomp α (C.eqToHom₂ (C.comp₁_id f₁)) :=
  C.hcomp_id_right α

theorem s2_comp_id_symm_nat (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.comp₁_id f₂).symm) α =
      C.vcomp (C.hcomp α (C.id₂ (C.id₁ a))) (C.eqToHom₂ (C.comp₁_id f₁).symm) := by
  have h := congrArg (fun x => C.vcomp (C.eqToHom₂ (C.comp₁_id f₂).symm)
    (C.vcomp x (C.eqToHom₂ (C.comp₁_id f₁).symm))) (C.hcomp_id_right α)
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id f₂).symm) (C.eqToHom₂ (C.comp₁_id f₂)),
      mate_eqToHom₂_symm_left, C.id_vcomp,
      mate_eqToHom₂_symm_right, C.vcomp_id] at h
  exact h.symm

theorem s2_assoc_nat (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂)) (C.hcomp (C.hcomp γ β) α) =
      C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁)) :=
  C.hcomp_assoc γ β α

theorem s2_assoc_symm_nat (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm) (C.hcomp γ (C.hcomp β α)) =
      C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm) := by
  have h := congrArg (fun x => C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm)
    (C.vcomp x (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm))) (C.hcomp_assoc γ β α)
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm) (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂)),
      mate_eqToHom₂_symm_left, C.id_vcomp,
      mate_eqToHom₂_symm_right, C.vcomp_id] at h
  exact h.symm

/-! ### Internal equivalences and naturality squares in a `Strict2Cat` -/

/-- An internal equivalence in a `Strict2Cat` (with explicit inverses for unit and counit). -/
structure S2Equiv (C : Strict2Cat) (x y : C.Obj) where
  to : C.Hom x y
  inv : C.Hom y x
  η : C.Hom2 (C.id₁ x) (C.comp₁ inv to)
  ηInv : C.Hom2 (C.comp₁ inv to) (C.id₁ x)
  ε : C.Hom2 (C.comp₁ to inv) (C.id₁ y)
  εInv : C.Hom2 (C.id₁ y) (C.comp₁ to inv)
  η_inv_hom : C.vcomp ηInv η = C.id₂ (C.id₁ x)
  η_hom_inv : C.vcomp η ηInv = C.id₂ (C.comp₁ inv to)
  ε_inv_hom : C.vcomp εInv ε = C.id₂ (C.comp₁ to inv)
  ε_hom_inv : C.vcomp ε εInv = C.id₂ (C.id₁ y)

/-- Naturality data relating two internal equivalences along 1-cells `m : x₁ → x₂` and `n : y₁ → y₂`. -/
structure S2EquivNat {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    (e₁ : S2Equiv C x₁ y₁) (e₂ : S2Equiv C x₂ y₂)
    (m : C.Hom x₁ x₂) (n : C.Hom y₁ y₂) where
  natTo : C.Hom2 (C.comp₁ e₂.to m) (C.comp₁ n e₁.to)
  natInv : C.Hom2 (C.comp₁ e₂.inv n) (C.comp₁ m e₁.inv)
  ηInv_nat :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ m))
      (C.vcomp (C.hcomp e₂.ηInv (C.id₂ m))
        (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m).symm)) =
    C.vcomp (C.eqToHom₂ (C.comp₁_id m))
      (C.vcomp (C.hcomp (C.id₂ m) e₁.ηInv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ m e₁.inv e₁.to))
          (C.vcomp (C.hcomp natInv (C.id₂ e₁.to))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm)
              (C.hcomp (C.id₂ e₂.inv) natTo)))))
  εInv_nat :
    C.vcomp (C.eqToHom₂ (C.assoc₁ n e₁.to e₁.inv))
      (C.vcomp (C.hcomp natTo (C.id₂ e₁.inv))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to m e₁.inv).symm)
          (C.vcomp (C.hcomp (C.id₂ e₂.to) natInv)
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv n))
              (C.vcomp (C.hcomp e₂.εInv (C.id₂ n))
                (C.eqToHom₂ (C.id_comp₁ n).symm)))))) =
    C.vcomp (C.hcomp (C.id₂ n) e₁.εInv)
      (C.eqToHom₂ (C.comp₁_id n).symm)

/-! ### 1-sided mate (`γ`, `δ`) -/

/-- Right-handed 1-sided mate: lifts `φInv : u ⇛ e.inv` to `u • e.to ⇛ id₁ x`. -/
def s2MateR {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {u : C.Hom y x} (φInv : C.Hom2 u e.inv) :
    C.Hom2 (C.comp₁ u e.to) (C.id₁ x) :=
  C.vcomp e.ηInv (C.hcomp φInv (C.id₂ e.to))

/-- Inverse of `s2MateR`: lifts `φ : e.inv ⇛ u` to `id₁ x ⇛ u • e.to`. -/
def s2MateRInv {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {u : C.Hom y x} (φ : C.Hom2 e.inv u) :
    C.Hom2 (C.id₁ x) (C.comp₁ u e.to) :=
  C.vcomp (C.hcomp φ (C.id₂ e.to)) e.η

theorem s2MateR_inv_hom {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {u : C.Hom y x}
    (φ : C.Hom2 e.inv u) (φInv : C.Hom2 u e.inv)
    (hφ : C.vcomp φ φInv = C.id₂ u) :
    C.vcomp (s2MateRInv e φ) (s2MateR e φInv) = C.id₂ (C.comp₁ u e.to) := by
  unfold s2MateR s2MateRInv
  rw [C.vcomp_assoc, ← C.vcomp_assoc e.η e.ηInv, e.η_hom_inv, C.id_vcomp,
      C.interchange, hφ, C.id_vcomp, C.hcomp_id]

theorem s2MateR_hom_inv {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {u : C.Hom y x}
    (φ : C.Hom2 e.inv u) (φInv : C.Hom2 u e.inv)
    (hφ : C.vcomp φInv φ = C.id₂ e.inv) :
    C.vcomp (s2MateR e φInv) (s2MateRInv e φ) = C.id₂ (C.id₁ x) := by
  unfold s2MateR s2MateRInv
  rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp φInv (C.id₂ e.to)),
      C.interchange, hφ, C.id_vcomp, C.hcomp_id, C.id_vcomp, e.η_inv_hom]

/-- Naturality transport for `s2MateR`. -/
theorem s2MateR_nat {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n)
    {u₁ : C.Hom y₁ x₁} {u₂ : C.Hom y₂ x₂}
    (φ₁Inv : C.Hom2 u₁ e₁.inv) (φ₂Inv : C.Hom2 u₂ e₂.inv)
    (natU : C.Hom2 (C.comp₁ u₂ n) (C.comp₁ m u₁))
    (hφ_nat : C.vcomp (C.hcomp (C.id₂ m) φ₁Inv) natU =
              C.vcomp N.natInv (C.hcomp φ₂Inv (C.id₂ n))) :
    C.vcomp (C.eqToHom₂ (C.id_comp₁ m))
      (C.vcomp (C.hcomp (s2MateR e₂ φ₂Inv) (C.id₂ m))
        (C.eqToHom₂ (C.assoc₁ u₂ e₂.to m).symm)) =
    C.vcomp (C.eqToHom₂ (C.comp₁_id m))
      (C.vcomp (C.hcomp (C.id₂ m) (s2MateR e₁ φ₁Inv))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ m u₁ e₁.to))
          (C.vcomp (C.hcomp natU (C.id₂ e₁.to))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ u₂ n e₁.to).symm)
              (C.hcomp (C.id₂ u₂) N.natTo))))) := by
  unfold s2MateR
  rw [s2_hcomp_vcomp_left]
  simp only [C.vcomp_assoc]
  rw [← s2_assoc_symm_nat C φ₂Inv (C.id₂ e₂.to) (C.id₂ m)]
  rw [← C.vcomp_assoc (C.hcomp e₂.ηInv (C.id₂ m)) (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m).symm),
      ← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ m)), N.ηInv_nat]
  simp only [C.vcomp_assoc]
  rw [C.hcomp_id e₂.to m,
      ← s2_interchange_LR C φ₂Inv N.natTo]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm),
      ← C.hcomp_id n e₁.to,
      s2_assoc_symm_nat C φ₂Inv (C.id₂ n) (C.id₂ e₁.to)]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp N.natInv (C.id₂ e₁.to)),
      ← s2_hcomp_vcomp_left, ← hφ_nat, s2_hcomp_vcomp_left]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m e₁.inv e₁.to)),
      s2_assoc_nat C (C.id₂ m) φ₁Inv (C.id₂ e₁.to)]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ m) e₁.ηInv), ← s2_hcomp_vcomp_right]

/-! ### 2-sided mate (`ω`) -/

/-- 2-sided mate: lifts `φInv : eR.inv • a ⇛ eL.inv` to `a • eL.to ⇛ eR.to`. -/
def s2MateLR {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x z) (a : C.Hom y z)
    (φInv : C.Hom2 (C.comp₁ eR.inv a) eL.inv) :
    C.Hom2 (C.comp₁ a eL.to) eR.to :=
  C.vcomp (C.eqToHom₂ (C.comp₁_id eR.to))
    (C.vcomp (C.hcomp (C.id₂ eR.to) eL.ηInv)
      (C.vcomp (C.hcomp (C.id₂ eR.to) (C.hcomp φInv (C.id₂ eL.to)))
        (C.vcomp (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to).symm))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)))
            (C.vcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to)))
              (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to)).symm))))))

/-- Inverse of `s2MateLR`: lifts `φ : eL.inv ⇛ eR.inv • a` to `eR.to ⇛ a • eL.to`. -/
def s2MateLRInv {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x z) (a : C.Hom y z)
    (φ : C.Hom2 eL.inv (C.comp₁ eR.inv a)) :
    C.Hom2 eR.to (C.comp₁ a eL.to) :=
  C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to)))
    (C.vcomp (C.hcomp eR.ε (C.id₂ (C.comp₁ a eL.to)))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)).symm)
        (C.vcomp (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to)))
          (C.vcomp (C.hcomp (C.id₂ eR.to) (C.hcomp φ (C.id₂ eL.to)))
            (C.vcomp (C.hcomp (C.id₂ eR.to) eL.η)
              (C.eqToHom₂ (C.comp₁_id eR.to).symm))))))

theorem s2MateLR_inv_hom {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x z) (a : C.Hom y z)
    (φ : C.Hom2 eL.inv (C.comp₁ eR.inv a))
    (φInv : C.Hom2 (C.comp₁ eR.inv a) eL.inv)
    (hφ : C.vcomp φ φInv = C.id₂ (C.comp₁ eR.inv a)) :
    C.vcomp (s2MateLRInv eL eR a φ) (s2MateLR eL eR a φInv) =
      C.id₂ (C.comp₁ a eL.to) := by
  unfold s2MateLR s2MateLRInv
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id eR.to).symm) (C.eqToHom₂ (C.comp₁_id eR.to)),
      mate_eqToHom₂_symm_left, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) eL.η) (C.hcomp (C.id₂ eR.to) eL.ηInv),
      ← s2_hcomp_vcomp_right, eL.η_hom_inv, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) (C.hcomp φ (C.id₂ eL.to)))
        (C.hcomp (C.id₂ eR.to) (C.hcomp φInv (C.id₂ eL.to))),
      ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, hφ, C.hcomp_id, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to)))
        (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to).symm)),
      ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_right, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)).symm)
        (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to))),
      mate_eqToHom₂_symm_left, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp eR.ε (C.id₂ (C.comp₁ a eL.to)))
        (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to))),
      ← s2_hcomp_vcomp_left, eR.ε_hom_inv, C.hcomp_id, C.id_vcomp]
  exact mate_eqToHom₂_symm_right C (C.id_comp₁ (C.comp₁ a eL.to))

theorem s2MateLR_hom_inv {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x z) (a : C.Hom y z)
    (φ : C.Hom2 eL.inv (C.comp₁ eR.inv a))
    (φInv : C.Hom2 (C.comp₁ eR.inv a) eL.inv)
    (hφ : C.vcomp φInv φ = C.id₂ eL.inv) :
    C.vcomp (s2MateLR eL eR a φInv) (s2MateLRInv eL eR a φ) =
      C.id₂ eR.to := by
  unfold s2MateLR s2MateLRInv
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to)).symm)
        (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to))),
      mate_eqToHom₂_symm_left, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to)))
        (C.hcomp eR.ε (C.id₂ (C.comp₁ a eL.to))),
      ← s2_hcomp_vcomp_left, eR.ε_inv_hom, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)))
        (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)).symm),
      mate_eqToHom₂_symm_right, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to).symm))
        (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to))),
      ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) (C.hcomp φInv (C.id₂ eL.to)))
        (C.hcomp (C.id₂ eR.to) (C.hcomp φ (C.id₂ eL.to))),
      ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, hφ, C.hcomp_id, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR.to) eL.ηInv) (C.hcomp (C.id₂ eR.to) eL.η),
      ← s2_hcomp_vcomp_right, eL.η_inv_hom, C.hcomp_id, C.id_vcomp]
  exact mate_eqToHom₂_symm_right C (C.comp₁_id eR.to)

/-- Pasting of two naturality 2-cells `natG : g₂ • n ⇛ p • g₁` and `natF : f₂ • m ⇛ n • f₁`. -/
def s2CompNat {C : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    {g₁ : C.Hom y₁ z₁} {g₂ : C.Hom y₂ z₂}
    {f₁ : C.Hom x₁ y₁} {f₂ : C.Hom x₂ y₂}
    (natG : C.Hom2 (C.comp₁ g₂ n) (C.comp₁ p g₁))
    (natF : C.Hom2 (C.comp₁ f₂ m) (C.comp₁ n f₁)) :
    C.Hom2 (C.comp₁ (C.comp₁ g₂ f₂) m) (C.comp₁ p (C.comp₁ g₁ f₁)) :=
  C.vcomp (C.eqToHom₂ (C.assoc₁ p g₁ f₁))
    (C.vcomp (C.hcomp natG (C.id₂ f₁))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ g₂ n f₁).symm)
        (C.vcomp (C.hcomp (C.id₂ g₂) natF)
          (C.eqToHom₂ (C.assoc₁ g₂ f₂ m)))))

theorem s2MateLR_eq {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x z) (a : C.Hom y z)
    (φInv : C.Hom2 (C.comp₁ eR.inv a) eL.inv) :
    s2MateLR eL eR a φInv =
      C.vcomp (C.eqToHom₂ (C.comp₁_id eR.to))
        (C.vcomp (C.hcomp (C.id₂ eR.to) (s2MateR eL φInv))
          (C.vcomp (C.hcomp (C.id₂ eR.to) (C.eqToHom₂ (C.assoc₁ eR.inv a eL.to).symm))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to eR.inv (C.comp₁ a eL.to)))
              (C.vcomp (C.hcomp eR.εInv (C.id₂ (C.comp₁ a eL.to)))
                (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a eL.to)).symm))))) := by
  unfold s2MateLR s2MateR
  rw [s2_hcomp_vcomp_right, C.vcomp_assoc]

private theorem s2_assoc_whiskerL_nat (C : Strict2Cat) {a b c d : C.Obj}
    (h : C.Hom c d) (g : C.Hom b c) {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h g f₂)) (C.hcomp (C.id₂ (C.comp₁ h g)) α) =
      C.vcomp (C.hcomp (C.id₂ h) (C.hcomp (C.id₂ g) α)) (C.eqToHom₂ (C.assoc₁ h g f₁)) := by
  rw [← C.hcomp_id h g]
  exact s2_assoc_nat C (C.id₂ h) (C.id₂ g) α

private theorem s2_assoc_whiskerL_symm_nat (C : Strict2Cat) {a b c d : C.Obj}
    (h : C.Hom c d) (g : C.Hom b c) {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h g f₂).symm) (C.hcomp (C.id₂ h) (C.hcomp (C.id₂ g) α)) =
      C.vcomp (C.hcomp (C.id₂ (C.comp₁ h g)) α) (C.eqToHom₂ (C.assoc₁ h g f₁).symm) := by
  rw [← C.hcomp_id h g]
  exact s2_assoc_symm_nat C (C.id₂ h) (C.id₂ g) α

private theorem s2_assoc_whiskerR_nat (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} (γ : C.Hom2 h₁ h₂) (g : C.Hom b c) (f : C.Hom a b) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g f)) (C.hcomp (C.hcomp γ (C.id₂ g)) (C.id₂ f)) =
      C.vcomp (C.hcomp γ (C.id₂ (C.comp₁ g f))) (C.eqToHom₂ (C.assoc₁ h₁ g f)) := by
  rw [← C.hcomp_id g f]
  exact s2_assoc_nat C γ (C.id₂ g) (C.id₂ f)

private theorem s2_assoc_whiskerR_symm_nat (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} (γ : C.Hom2 h₁ h₂) (g : C.Hom b c) (f : C.Hom a b) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g f).symm) (C.hcomp γ (C.id₂ (C.comp₁ g f))) =
      C.vcomp (C.hcomp (C.hcomp γ (C.id₂ g)) (C.id₂ f)) (C.eqToHom₂ (C.assoc₁ h₁ g f).symm) := by
  rw [← C.hcomp_id g f]
  exact s2_assoc_symm_nat C γ (C.id₂ g) (C.id₂ f)

private theorem s2_group_natInv_natA_natTo {C : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    {eR₁inv : C.Hom z₁ x₁} {eR₂inv : C.Hom z₂ x₂}
    {eL₁to : C.Hom x₁ y₁} {eL₂to : C.Hom x₂ y₂}
    {a₁ : C.Hom y₁ z₁} {a₂ : C.Hom y₂ z₂}
    (natInv : C.Hom2 (C.comp₁ eR₂inv p) (C.comp₁ m eR₁inv))
    (natA : C.Hom2 (C.comp₁ a₂ n) (C.comp₁ p a₁))
    (natTo : C.Hom2 (C.comp₁ eL₂to m) (C.comp₁ n eL₁to)) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ eR₁inv a₁) eL₁to))
      (C.vcomp (C.hcomp (s2CompNat natInv natA) (C.id₂ eL₁to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂inv a₂) n eL₁to).symm)
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ eR₂inv a₂)) natTo)
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ (C.comp₁ eL₂to m)).symm)
              (C.hcomp (C.id₂ eR₂inv) (C.eqToHom₂ (C.assoc₁ a₂ eL₂to m))))))) =
    C.vcomp (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ eR₁inv a₁ eL₁to).symm))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ m eR₁inv (C.comp₁ a₁ eL₁to)))
        (C.vcomp (C.hcomp natInv (C.id₂ (C.comp₁ a₁ eL₁to)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂inv p (C.comp₁ a₁ eL₁to)).symm)
            (C.hcomp (C.id₂ eR₂inv) (s2CompNat natA natTo))))) := by
  unfold s2CompNat
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
  -- 1. Convert `(natInv * id₂ a₁) * id₂ eL₁to` to `natInv * id₂ (a₁ • eL₁to)`
  have h1 :
      C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ eR₁inv a₁) eL₁to))
        (C.hcomp (C.eqToHom₂ (C.assoc₁ m eR₁inv a₁)) (C.id₂ eL₁to)) =
      C.vcomp (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ eR₁inv a₁ eL₁to).symm))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ m eR₁inv (C.comp₁ a₁ eL₁to)))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ m eR₁inv) a₁ eL₁to))) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m (C.comp₁ eR₁inv a₁) eL₁to))
        (C.hcomp (C.eqToHom₂ (C.assoc₁ m eR₁inv a₁)) (C.id₂ eL₁to)),
      h1]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ m eR₁inv) a₁ eL₁to)),
      s2_assoc_whiskerR_nat C natInv a₁ eL₁to]
  simp only [C.vcomp_assoc]
  -- 2. Convert `(id₂ eR₂inv * natA) * id₂ eL₁to` to `id₂ eR₂inv * (natA * id₂ eL₁to)`
  have h2 :
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂inv p) a₁ eL₁to))
        (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂inv p a₁).symm) (C.id₂ eL₁to)) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂inv p (C.comp₁ a₁ eL₁to)).symm)
        (C.vcomp (C.hcomp (C.id₂ eR₂inv) (C.eqToHom₂ (C.assoc₁ p a₁ eL₁to)))
          (C.eqToHom₂ (C.assoc₁ eR₂inv (C.comp₁ p a₁) eL₁to))) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂inv p) a₁ eL₁to))
        (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂inv p a₁).symm) (C.id₂ eL₁to)),
      h2]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂inv (C.comp₁ p a₁) eL₁to)),
      s2_assoc_nat C (C.id₂ eR₂inv) natA (C.id₂ eL₁to)]
  simp only [C.vcomp_assoc]
  -- 3. Convert `id₂ (eR₂inv • a₂) * natTo` to `id₂ eR₂inv * (id₂ a₂ * natTo)`
  have h3 :
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂inv (C.comp₁ a₂ n) eL₁to))
        (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ n)) (C.id₂ eL₁to))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂inv a₂) n eL₁to).symm)) =
      C.vcomp (C.hcomp (C.id₂ eR₂inv) (C.eqToHom₂ (C.assoc₁ a₂ n eL₁to).symm))
        (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ (C.comp₁ n eL₁to))) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ n)) (C.id₂ eL₁to))
        (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂inv a₂) n eL₁to).symm),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂inv (C.comp₁ a₂ n) eL₁to)),
      h3]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ (C.comp₁ n eL₁to))),
      s2_assoc_whiskerL_nat C eR₂inv a₂ natTo]
  simp only [C.vcomp_assoc]
  -- 4. Collapse final `eqToHom₂`s
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ (C.comp₁ eL₂to m)))
        (C.eqToHom₂ (C.assoc₁ eR₂inv a₂ (C.comp₁ eL₂to m)).symm),
      mate_eqToHom₂_symm_right, C.id_vcomp]

/-- Naturality transport for `s2MateLR`. -/
theorem s2MateLR_nat {C : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {eL₁ : S2Equiv C x₁ y₁} {eL₂ : S2Equiv C x₂ y₂}
    {eR₁ : S2Equiv C x₁ z₁} {eR₂ : S2Equiv C x₂ z₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    (NL : S2EquivNat eL₁ eL₂ m n) (NR : S2EquivNat eR₁ eR₂ m p)
    {a₁ : C.Hom y₁ z₁} {a₂ : C.Hom y₂ z₂}
    (natA : C.Hom2 (C.comp₁ a₂ n) (C.comp₁ p a₁))
    (φ₁Inv : C.Hom2 (C.comp₁ eR₁.inv a₁) eL₁.inv)
    (φ₂Inv : C.Hom2 (C.comp₁ eR₂.inv a₂) eL₂.inv)
    (hφ_nat : C.vcomp (C.hcomp (C.id₂ m) φ₁Inv) (s2CompNat NR.natInv natA) =
              C.vcomp NL.natInv (C.hcomp φ₂Inv (C.id₂ n))) :
    C.vcomp (C.hcomp (C.id₂ p) (s2MateLR eL₁ eR₁ a₁ φ₁Inv))
      (s2CompNat natA NL.natTo) =
    C.vcomp NR.natTo
      (C.hcomp (s2MateLR eL₂ eR₂ a₂ φ₂Inv) (C.id₂ m)) := by
  symm
  rw [s2MateLR_eq eL₂ eR₂ a₂ φ₂Inv, s2MateLR_eq eL₁ eR₁ a₁ φ₁Inv]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
  -- Step 1: Move `eR₂.to` to the outside around `s2MateR eL₂ φ₂Inv * id₂ m`
  have h_top :
      C.hcomp (C.eqToHom₂ (C.comp₁_id eR₂.to)) (C.id₂ m) =
      C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.id_comp₁ m)))
        (C.eqToHom₂ (C.assoc₁ eR₂.to (C.id₁ x₂) m)) := by
    rw [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
  rw [h_top]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to (C.id₁ x₂) m)),
      s2_assoc_nat C (C.id₂ eR₂.to) (s2MateR eL₂ φ₂Inv) (C.id₂ m)]
  simp only [C.vcomp_assoc]
  have h_mid1 :
      C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ (C.comp₁ eR₂.inv a₂) eL₂.to) m))
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ eL₂.to).symm)) (C.id₂ m))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ a₂ eL₂.to))) (C.id₂ m))) =
      C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.inv a₂) eL₂.to m).symm))
        (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ (C.comp₁ eL₂.to m)).symm))
          (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ eR₂.inv) (C.eqToHom₂ (C.assoc₁ a₂ eL₂.to m))))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ (C.comp₁ a₂ eL₂.to) m)))
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to eR₂.inv) (C.comp₁ a₂ eL₂.to) m))))) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ eL₂.to).symm)) (C.id₂ m)),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ (C.comp₁ eR₂.inv a₂) eL₂.to) m)),
      h_mid1]
  simp only [C.vcomp_assoc]
  -- Step 2: Apply `s2MateR_nat` inside `C.hcomp (C.id₂ eR₂.to) _`
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.hcomp (s2MateR eL₂ φ₂Inv) (C.id₂ m)))
        (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.inv a₂) eL₂.to m).symm)),
      ← s2_hcomp_vcomp_right,
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.id_comp₁ m))),
      ← s2_hcomp_vcomp_right,
      s2MateR_nat NL φ₁Inv φ₂Inv (s2CompNat NR.natInv natA) hφ_nat]
  simp only [s2_hcomp_vcomp_right, C.vcomp_assoc]
  -- Step 3: Slide `s2MateR eL₁ φ₁Inv` past `NR.natTo`
  have h_slide_mateR :
      C.vcomp NR.natTo
        (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.comp₁_id m)))
          (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ m) (s2MateR eL₁ φ₁Inv)))) =
      C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.comp₁_id eR₁.to)))
        (C.vcomp (C.hcomp (C.id₂ p) (C.hcomp (C.id₂ eR₁.to) (s2MateR eL₁ φ₁Inv)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)))
            (C.vcomp (C.hcomp NR.natTo (C.id₂ (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)))
              (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)).symm)))) := by
    have h1 :
        C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.comp₁_id m)) =
        C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ eR₂.to m)))
          (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.id₁ x₁)).symm) := by
      rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_hcomp_id_left]
    rw [h1, C.vcomp_assoc,
        ← C.vcomp_assoc NR.natTo (C.eqToHom₂ (C.comp₁_id (C.comp₁ eR₂.to m))),
        ← s2_comp_id_nat C NR.natTo,
        C.vcomp_assoc,
        s2_assoc_whiskerL_symm_nat C eR₂.to m (s2MateR eL₁ φ₁Inv),
        ← C.vcomp_assoc (C.hcomp NR.natTo (C.id₂ (C.id₁ x₁))),
        s2_interchange_LR C NR.natTo (s2MateR eL₁ φ₁Inv),
        C.vcomp_assoc,
        ← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id (C.comp₁ p eR₁.to)))]
    have h2 :
        C.eqToHom₂ (C.comp₁_id (C.comp₁ p eR₁.to)) =
        C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.comp₁_id eR₁.to)))
          (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.id₁ x₁))) := by
      rw [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [h2, C.vcomp_assoc, C.vcomp_assoc,
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.id₁ x₁))),
        s2_assoc_whiskerL_nat C p eR₁.to (s2MateR eL₁ φ₁Inv)]
    simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.comp₁_id m)))
        (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ m) (s2MateR eL₁ φ₁Inv))),
      ← C.vcomp_assoc NR.natTo,
      h_slide_mateR]
  simp only [C.vcomp_assoc]
  -- Step 4: Group `natInv`, `natA`, `NL.natTo` inside `C.hcomp (C.id₂ eR₂.to) _`
  have h_grp := congrArg (C.hcomp (C.id₂ eR₂.to))
    (s2_group_natInv_natA_natTo NR.natInv natA NL.natTo)
  simp only [s2_hcomp_vcomp_right] at h_grp
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ (C.comp₁ eL₂.to m)).symm))
        (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ eR₂.inv) (C.eqToHom₂ (C.assoc₁ a₂ eL₂.to m)))),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ (C.comp₁ eR₂.inv a₂)) NL.natTo)),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.inv a₂) n eL₁.to).symm)),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.hcomp (s2CompNat NR.natInv natA) (C.id₂ eL₁.to))),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ m (C.comp₁ eR₁.inv a₁) eL₁.to))),
      h_grp]
  simp only [C.vcomp_assoc]
  -- Step 5: Slide `s2CompNat natA NL.natTo` past `eR₂.εInv` to the bottom!
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to eR₂.inv) (C.comp₁ a₂ eL₂.to) m))
        (C.hcomp (C.hcomp eR₂.εInv (C.id₂ (C.comp₁ a₂ eL₂.to))) (C.id₂ m)),
      s2_assoc_whiskerR_nat C eR₂.εInv (C.comp₁ a₂ eL₂.to) m]
  simp only [C.vcomp_assoc]
  have h_bot :
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ z₂) (C.comp₁ a₂ eL₂.to) m))
        (C.hcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a₂ eL₂.to)).symm) (C.id₂ m)) =
      C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ a₂ eL₂.to) m)).symm := by
    rw [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [h_bot]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ eR₂.inv) (s2CompNat natA NL.natTo)))
        (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ (C.comp₁ a₂ eL₂.to) m))),
      ← s2_assoc_whiskerL_nat C eR₂.to eR₂.inv (s2CompNat natA NL.natTo)]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ eR₂.to eR₂.inv)) (s2CompNat natA NL.natTo))
        (C.hcomp eR₂.εInv (C.id₂ (C.comp₁ (C.comp₁ a₂ eL₂.to) m))),
      ← s2_interchange_LR C eR₂.εInv (s2CompNat natA NL.natTo)]
  simp only [C.vcomp_assoc]
  rw [← s2_id_comp_symm_nat C (s2CompNat natA NL.natTo)]
  -- Step 6: Slide `eqToHom₂ (assoc₁ eR₁.inv a₁ eL₁.to).symm` past `NR.natTo`
  have h_slide_assoc :
      C.vcomp (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)))
        (C.vcomp (C.hcomp NR.natTo (C.id₂ (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)).symm)
            (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm))))) =
      C.vcomp (C.hcomp (C.id₂ p) (C.hcomp (C.id₂ eR₁.to) (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))))
          (C.vcomp (C.hcomp NR.natTo (C.id₂ (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))))
            (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))).symm))) := by
    rw [s2_assoc_whiskerL_symm_nat C eR₂.to m (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm),
        ← C.vcomp_assoc (C.hcomp NR.natTo (C.id₂ (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to))),
        s2_interchange_LR C NR.natTo (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm),
        C.vcomp_assoc,
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to))),
        s2_assoc_whiskerL_nat C p eR₁.to (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm)]
    simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to)).symm)
        (C.hcomp (C.id₂ eR₂.to) (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ eR₁.inv a₁ eL₁.to).symm))),
      ← C.vcomp_assoc (C.hcomp NR.natTo (C.id₂ (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to))),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ (C.comp₁ eR₁.inv a₁) eL₁.to))),
      h_slide_assoc]
  simp only [C.vcomp_assoc]
  -- Step 7: Apply `NR.εInv_nat` whiskered on the right by `w₁ := C.comp₁ a₁ eL₁.to`!
  have h_eps :
      C.vcomp (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))))
        (C.vcomp (C.hcomp NR.natTo (C.id₂ (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))).symm)
            (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ m eR₁.inv (C.comp₁ a₁ eL₁.to))))
              (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.hcomp NR.natInv (C.id₂ (C.comp₁ a₁ eL₁.to))))
                (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv p (C.comp₁ a₁ eL₁.to)).symm))
                  (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ p (C.comp₁ a₁ eL₁.to))))
                    (C.vcomp (C.hcomp eR₂.εInv (C.id₂ (C.comp₁ p (C.comp₁ a₁ eL₁.to))))
                      (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p (C.comp₁ a₁ eL₁.to))).symm)))))))) =
      C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.assoc₁ eR₁.to eR₁.inv (C.comp₁ a₁ eL₁.to))))
        (C.vcomp (C.hcomp (C.id₂ p) (C.hcomp eR₁.εInv (C.id₂ (C.comp₁ a₁ eL₁.to))))
          (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ a₁ eL₁.to)).symm))) := by
    let w := C.comp₁ a₁ eL₁.to
    have hε := congrArg (fun x => C.hcomp x (C.id₂ w)) NR.εInv_nat
    simp only [s2_hcomp_vcomp_left] at hε
    have ha :
        C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ eR₁.inv w)) =
        C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.assoc₁ eR₁.to eR₁.inv w)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ p (C.comp₁ eR₁.to eR₁.inv) w))
            (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ p eR₁.to eR₁.inv)) (C.id₂ w))
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ p eR₁.to) eR₁.inv w).symm))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [ha]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ p eR₁.to) eR₁.inv w).symm),
        s2_assoc_whiskerR_symm_nat C NR.natTo eR₁.inv w]
    simp only [C.vcomp_assoc]
    have hb :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to m) eR₁.inv w).symm)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ eR₁.inv w)).symm)
            (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ m eR₁.inv w)))) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂.to m eR₁.inv).symm) (C.id₂ w))
          (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ m eR₁.inv) w).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ eR₁.inv w)).symm),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to m) eR₁.inv w).symm),
        hb]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ m eR₁.inv) w).symm),
        s2_assoc_symm_nat C (C.id₂ eR₂.to) NR.natInv (C.id₂ w)]
    simp only [C.vcomp_assoc]
    have hc :
        C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ eR₂.inv p) w).symm)
          (C.vcomp (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv p w).symm))
            (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ p w)))) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv p)) (C.id₂ w))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to eR₂.inv) p w).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv p w).symm)),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to (C.comp₁ eR₂.inv p) w).symm),
        hc]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ eR₂.to eR₂.inv) p w).symm),
        s2_assoc_whiskerR_symm_nat C eR₂.εInv p w]
    simp only [C.vcomp_assoc]
    have hd :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ z₂) p w).symm)
          (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p w)).symm) =
        C.hcomp (C.eqToHom₂ (C.id_comp₁ p).symm) (C.id₂ w) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [hd]
    rw [hε]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p (C.comp₁ eR₁.to eR₁.inv) w)),
        s2_assoc_nat C (C.id₂ p) eR₁.εInv (C.id₂ w)]
    simp only [C.vcomp_assoc]
    have he :
        C.vcomp (C.eqToHom₂ (C.assoc₁ p (C.id₁ z₁) w))
          (C.hcomp (C.eqToHom₂ (C.comp₁_id p).symm) (C.id₂ w)) =
        C.hcomp (C.id₂ p) (C.eqToHom₂ (C.id_comp₁ w).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [he]
  rw [← C.vcomp_assoc (C.hcomp eR₂.εInv (C.id₂ (C.comp₁ p (C.comp₁ a₁ eL₁.to))))
        (C.eqToHom₂ (C.id_comp₁ (C.comp₁ p (C.comp₁ a₁ eL₁.to))).symm),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to eR₂.inv (C.comp₁ p (C.comp₁ a₁ eL₁.to)))),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ eR₂.inv p (C.comp₁ a₁ eL₁.to)).symm)),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.hcomp NR.natInv (C.id₂ (C.comp₁ a₁ eL₁.to)))),
      ← C.vcomp_assoc (C.hcomp (C.id₂ eR₂.to) (C.eqToHom₂ (C.assoc₁ m eR₁.inv (C.comp₁ a₁ eL₁.to)))),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ eR₂.to m (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to))).symm),
      ← C.vcomp_assoc (C.hcomp NR.natTo (C.id₂ (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to)))),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p eR₁.to (C.comp₁ eR₁.inv (C.comp₁ a₁ eL₁.to)))),
      h_eps]
  simp only [C.vcomp_assoc]

/-! ### Composition & Gray-category whiskering of `S2Equiv` -/

/-- Whisker an `S2Equiv` on the left by a 1-cell `k` in a `GrayCategory`. -/
def S2Equiv.whiskerL_gray {G : GrayCategory} {a b c : G.Obj}
    (k : G.Hom₁ b c) {f g : G.Hom₁ a b}
    (e : S2Equiv (G.hom a b) f g) :
    S2Equiv (G.hom a c) (G.comp₁ k f) (G.comp₁ k g) where
  to := G.whiskerL₂ k e.to
  inv := G.whiskerL₂ k e.inv
  η := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k e.inv e.to))
    ((G.hom a c).vcomp (G.whiskerL₃ k e.η) (G.eqToHom₃ (G.whiskerL₂_id k f).symm))
  ηInv := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_id k f))
    ((G.hom a c).vcomp (G.whiskerL₃ k e.ηInv) (G.eqToHom₃ (G.whiskerL₂_comp k e.inv e.to).symm))
  ε := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_id k g))
    ((G.hom a c).vcomp (G.whiskerL₃ k e.ε) (G.eqToHom₃ (G.whiskerL₂_comp k e.to e.inv).symm))
  εInv := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k e.to e.inv))
    ((G.hom a c).vcomp (G.whiskerL₃ k e.εInv) (G.eqToHom₃ (G.whiskerL₂_id k g).symm))
  η_inv_hom := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerL₂_comp k e.inv e.to).symm)
          (G.eqToHom₃ (G.whiskerL₂_comp k e.inv e.to)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerL₃ k e.ηInv) (G.whiskerL₃ k e.η),
        ← G.whiskerL₃_vcomp, e.η_inv_hom, G.whiskerL₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerL₂_id k f)
  η_hom_inv := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerL₂_id k f).symm)
          (G.eqToHom₃ (G.whiskerL₂_id k f)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerL₃ k e.η) (G.whiskerL₃ k e.ηInv),
        ← G.whiskerL₃_vcomp, e.η_hom_inv, G.whiskerL₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerL₂_comp k e.inv e.to)
  ε_inv_hom := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerL₂_id k g).symm)
          (G.eqToHom₃ (G.whiskerL₂_id k g)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerL₃ k e.εInv) (G.whiskerL₃ k e.ε),
        ← G.whiskerL₃_vcomp, e.ε_inv_hom, G.whiskerL₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerL₂_comp k e.to e.inv)
  ε_hom_inv := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerL₂_comp k e.to e.inv).symm)
          (G.eqToHom₃ (G.whiskerL₂_comp k e.to e.inv)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerL₃ k e.ε) (G.whiskerL₃ k e.εInv),
        ← G.whiskerL₃_vcomp, e.ε_hom_inv, G.whiskerL₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerL₂_id k g)

/-- Whisker an `S2Equiv` on the right by a 1-cell `f` in a `GrayCategory`. -/
def S2Equiv.whiskerR_gray {G : GrayCategory} {a b c : G.Obj}
    {g h : G.Hom₁ b c} (e : S2Equiv (G.hom b c) g h)
    (f : G.Hom₁ a b) :
    S2Equiv (G.hom a c) (G.comp₁ g f) (G.comp₁ h f) where
  to := G.whiskerR₂ e.to f
  inv := G.whiskerR₂ e.inv f
  η := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp e.inv e.to f))
    ((G.hom a c).vcomp (G.whiskerR₃ e.η f) (G.eqToHom₃ (G.whiskerR₂_id g f).symm))
  ηInv := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_id g f))
    ((G.hom a c).vcomp (G.whiskerR₃ e.ηInv f) (G.eqToHom₃ (G.whiskerR₂_comp e.inv e.to f).symm))
  ε := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_id h f))
    ((G.hom a c).vcomp (G.whiskerR₃ e.ε f) (G.eqToHom₃ (G.whiskerR₂_comp e.to e.inv f).symm))
  εInv := (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp e.to e.inv f))
    ((G.hom a c).vcomp (G.whiskerR₃ e.εInv f) (G.eqToHom₃ (G.whiskerR₂_id h f).symm))
  η_inv_hom := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerR₂_comp e.inv e.to f).symm)
          (G.eqToHom₃ (G.whiskerR₂_comp e.inv e.to f)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerR₃ e.ηInv f) (G.whiskerR₃ e.η f),
        ← G.whiskerR₃_vcomp, e.η_inv_hom, G.whiskerR₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerR₂_id g f)
  η_hom_inv := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerR₂_id g f).symm)
          (G.eqToHom₃ (G.whiskerR₂_id g f)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerR₃ e.η f) (G.whiskerR₃ e.ηInv f),
        ← G.whiskerR₃_vcomp, e.η_hom_inv, G.whiskerR₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerR₂_comp e.inv e.to f)
  ε_inv_hom := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerR₂_id h f).symm)
          (G.eqToHom₃ (G.whiskerR₂_id h f)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerR₃ e.εInv f) (G.whiskerR₃ e.ε f),
        ← G.whiskerR₃_vcomp, e.ε_inv_hom, G.whiskerR₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerR₂_comp e.to e.inv f)
  ε_hom_inv := by
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc (G.eqToHom₃ (G.whiskerR₂_comp e.to e.inv f).symm)
          (G.eqToHom₃ (G.whiskerR₂_comp e.to e.inv f)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc (G.whiskerR₃ e.ε f) (G.whiskerR₃ e.εInv f),
        ← G.whiskerR₃_vcomp, e.ε_hom_inv, G.whiskerR₃_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_right (G.hom a c) (G.whiskerR₂_id h f)

/-- Vertical composition of two `S2Equiv`s in a `Strict2Cat`. -/
def S2Equiv.comp {C : Strict2Cat} {x y z : C.Obj}
    (d : S2Equiv C y z) (e : S2Equiv C x y) : S2Equiv C x z where
  to := C.comp₁ d.to e.to
  inv := C.comp₁ e.inv d.inv
  η :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to e.to)).symm)
      (C.vcomp (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to)))
        (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to)))
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to).symm)) e.η)))
  ηInv :=
    C.vcomp e.ηInv
      (C.vcomp (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to)))
        (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp d.ηInv (C.id₂ e.to)))
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to).symm))
            (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to e.to))))))
  ε :=
    C.vcomp d.ε
      (C.vcomp (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv)))
        (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv)))
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv).symm))
            (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv d.inv))))))
  εInv :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv d.inv)).symm)
      (C.vcomp (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv)))
        (C.vcomp (C.hcomp (C.id₂ d.to) (C.hcomp e.εInv (C.id₂ d.inv)))
          (C.vcomp (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv).symm)) d.εInv)))
  η_inv_hom := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to e.to)))
          (C.eqToHom₂ (C.assoc₁ e.inv d.inv (C.comp₁ d.to e.to)).symm),
        mate_eqToHom₂_symm_right, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to).symm))
          (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to))),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.hcomp d.ηInv (C.id₂ e.to)))
          (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to))),
        ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, d.η_inv_hom,
        C.hcomp_id, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to)))
          (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to).symm)),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_right, C.hcomp_id, C.id_vcomp]
    exact e.η_inv_hom
  η_hom_inv := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc e.η e.ηInv, e.η_hom_inv, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to).symm))
          (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.id_comp₁ e.to))),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.hcomp d.η (C.id₂ e.to)))
          (C.hcomp (C.id₂ e.inv) (C.hcomp d.ηInv (C.id₂ e.to))),
        ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, d.η_hom_inv,
        C.hcomp_id, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to)))
          (C.hcomp (C.id₂ e.inv) (C.eqToHom₂ (C.assoc₁ d.inv d.to e.to).symm)),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_right, C.hcomp_id, C.id_vcomp]
    exact mate_eqToHom₂_symm_left C (C.assoc₁ e.inv d.inv (C.comp₁ d.to e.to))
  ε_inv_hom := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc d.εInv d.ε, d.ε_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv).symm))
          (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv))),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.hcomp e.εInv (C.id₂ d.inv)))
          (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv))),
        ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, e.ε_inv_hom,
        C.hcomp_id, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv)))
          (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv).symm)),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_right, C.hcomp_id, C.id_vcomp]
    exact mate_eqToHom₂_symm_left C (C.assoc₁ d.to e.to (C.comp₁ e.inv d.inv))
  ε_hom_inv := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv d.inv)))
          (C.eqToHom₂ (C.assoc₁ d.to e.to (C.comp₁ e.inv d.inv)).symm),
        mate_eqToHom₂_symm_right, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv).symm))
          (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.assoc₁ e.to e.inv d.inv))),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.hcomp e.ε (C.id₂ d.inv)))
          (C.hcomp (C.id₂ d.to) (C.hcomp e.εInv (C.id₂ d.inv))),
        ← s2_hcomp_vcomp_right, ← s2_hcomp_vcomp_left, e.ε_hom_inv,
        C.hcomp_id, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv)))
          (C.hcomp (C.id₂ d.to) (C.eqToHom₂ (C.id_comp₁ d.inv).symm)),
        ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_right, C.hcomp_id, C.id_vcomp]
    exact d.ε_hom_inv

/-! ### Lifting `PseudonaturalAdjointEquiv`, rebinding, and composing `S2EquivNat` -/

/-- Lift a `PseudonaturalAdjointEquiv` into `Bicategory.ofStrict2Cat C` at an object `a`. -/
def S2Equiv.ofPsNatAdjEquiv {B : Bicategory} {C : Strict2Cat}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat C)}
    (e : PseudonaturalAdjointEquiv F G) (a : B.Obj) :
    S2Equiv C (F.mapObj a) (G.mapObj a) where
  to := e.toFun.app a
  inv := e.invFun.app a
  η := e.unit.hom.app a
  ηInv := e.unit.inv.app a
  ε := e.counit.hom.app a
  εInv := e.counit.inv.app a
  η_inv_hom := e.unit.inv_hom a
  η_hom_inv := e.unit.hom_inv a
  ε_inv_hom := e.counit.inv_hom a
  ε_hom_inv := e.counit.hom_inv a

/-- Lift a `PseudonaturalAdjointEquiv` into `Bicategory.ofStrict2Cat C` along a 1-cell `f`. -/
def S2EquivNat.ofPsNatAdjEquiv {B : Bicategory} {C : Strict2Cat}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat C)}
    (e : PseudonaturalAdjointEquiv F G) {a b : B.Obj} (f : B.Hom a b) :
    S2EquivNat (S2Equiv.ofPsNatAdjEquiv e a) (S2Equiv.ofPsNatAdjEquiv e b)
      (F.mapHom f) (G.mapHom f) where
  natTo := e.toFun.natHom f
  natInv := e.invFun.natHom f
  ηInv_nat := by
    let uA : C.Hom2 (C.comp₁ (e.invFun.app a) (e.toFun.app a)) (C.id₁ (F.mapObj a)) :=
      e.unit.inv.app a
    let uB : C.Hom2 (C.comp₁ (e.invFun.app b) (e.toFun.app b)) (C.id₁ (F.mapObj b)) :=
      e.unit.inv.app b
    have hnat :
        C.vcomp (C.hcomp (C.id₂ (F.mapHom f)) uA)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (F.mapHom f) (e.invFun.app a) (e.toFun.app a)))
            (C.vcomp (C.hcomp (e.invFun.natHom f) (C.id₂ (e.toFun.app a)))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ (e.invFun.app b) (G.mapHom f) (e.toFun.app a)).symm)
                (C.vcomp (C.hcomp (C.id₂ (e.invFun.app b)) (e.toFun.natHom f))
                  (C.eqToHom₂ (C.assoc₁ (e.invFun.app b) (e.toFun.app b) (F.mapHom f))))))) =
        C.vcomp (C.vcomp (C.eqToHom₂ (C.comp₁_id (F.mapHom f)).symm)
                  (C.eqToHom₂ (C.id_comp₁ (F.mapHom f))))
          (C.hcomp uB (C.id₂ (F.mapHom f))) :=
      e.unit.inv.naturality f
    have h := congrArg (fun x => C.vcomp (C.eqToHom₂ (C.comp₁_id (F.mapHom f)))
      (C.vcomp x (C.eqToHom₂ (C.assoc₁ (e.invFun.app b) (e.toFun.app b) (F.mapHom f)).symm))) hnat
    simp only [C.vcomp_assoc] at h
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id (F.mapHom f)))
          (C.eqToHom₂ (C.comp₁_id (F.mapHom f)).symm),
        mate_eqToHom₂_symm_right C (C.comp₁_id (F.mapHom f)), C.id_vcomp,
        mate_eqToHom₂_symm_right C (C.assoc₁ (e.invFun.app b) (e.toFun.app b) (F.mapHom f)),
        C.vcomp_id] at h
    exact h.symm
  εInv_nat := by
    let cA : C.Hom2 (C.id₁ (G.mapObj a)) (C.comp₁ (e.toFun.app a) (e.invFun.app a)) :=
      e.counit.inv.app a
    let cB : C.Hom2 (C.id₁ (G.mapObj b)) (C.comp₁ (e.toFun.app b) (e.invFun.app b)) :=
      e.counit.inv.app b
    have hnat :
        C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) cA)
          (C.vcomp (C.eqToHom₂ (C.comp₁_id (G.mapHom f)).symm)
            (C.eqToHom₂ (C.id_comp₁ (G.mapHom f)))) =
        C.vcomp
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.mapHom f) (e.toFun.app a) (e.invFun.app a)))
            (C.vcomp (C.hcomp (e.toFun.natHom f) (C.id₂ (e.invFun.app a)))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ (e.toFun.app b) (F.mapHom f) (e.invFun.app a)).symm)
                (C.vcomp (C.hcomp (C.id₂ (e.toFun.app b)) (e.invFun.natHom f))
                  (C.eqToHom₂ (C.assoc₁ (e.toFun.app b) (e.invFun.app b) (G.mapHom f)))))))
          (C.hcomp cB (C.id₂ (G.mapHom f))) :=
      e.counit.inv.naturality f
    have h := congrArg (fun x => C.vcomp x (C.eqToHom₂ (C.id_comp₁ (G.mapHom f)).symm)) hnat
    simp only [C.vcomp_assoc] at h
    rw [mate_eqToHom₂_symm_left, C.vcomp_id] at h
    exact h.symm

/-- Rebind the `to` and `inv` 1-cells of an `S2Equiv` along propositional equalities. -/
def S2Equiv.rebind {C : Strict2Cat} {x y : C.Obj}
    (e : S2Equiv C x y) {to' : C.Hom x y} {inv' : C.Hom y x}
    (hto : to' = e.to) (hinv : inv' = e.inv) : S2Equiv C x y where
  to := to'
  inv := inv'
  η := C.vcomp (C.eqToHom₂ (congr (congrArg C.comp₁ hinv) hto).symm) e.η
  ηInv := C.vcomp e.ηInv (C.eqToHom₂ (congr (congrArg C.comp₁ hinv) hto))
  ε := C.vcomp e.ε (C.eqToHom₂ (congr (congrArg C.comp₁ hto) hinv))
  εInv := C.vcomp (C.eqToHom₂ (congr (congrArg C.comp₁ hto) hinv).symm) e.εInv
  η_inv_hom := by
    subst hto; subst hinv; simp only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]; exact e.η_inv_hom
  η_hom_inv := by
    subst hto; subst hinv; simp only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]; exact e.η_hom_inv
  ε_inv_hom := by
    subst hto; subst hinv; simp only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]; exact e.ε_inv_hom
  ε_hom_inv := by
    subst hto; subst hinv; simp only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]; exact e.ε_hom_inv

/-- Rebind an `S2EquivNat` along equalities of `to`, `inv`, `m`, `n`. -/
def S2EquivNat.rebind {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n)
    {to₁' : C.Hom x₁ y₁} {inv₁' : C.Hom y₁ x₁} (hto₁ : to₁' = e₁.to) (hinv₁ : inv₁' = e₁.inv)
    {to₂' : C.Hom x₂ y₂} {inv₂' : C.Hom y₂ x₂} (hto₂ : to₂' = e₂.to) (hinv₂ : inv₂' = e₂.inv)
    {m' : C.Hom x₁ x₂} {n' : C.Hom y₁ y₂} (hm : m' = m) (hn : n' = n) :
    S2EquivNat (e₁.rebind hto₁ hinv₁) (e₂.rebind hto₂ hinv₂) m' n' where
  natTo := C.vcomp (C.eqToHom₂ (congr (congrArg C.comp₁ hn) hto₁).symm)
    (C.vcomp N.natTo (C.eqToHom₂ (congr (congrArg C.comp₁ hto₂) hm)))
  natInv := C.vcomp (C.eqToHom₂ (congr (congrArg C.comp₁ hm) hinv₁).symm)
    (C.vcomp N.natInv (C.eqToHom₂ (congr (congrArg C.comp₁ hinv₂) hn)))
  ηInv_nat := by
    subst hto₁; subst hinv₁; subst hto₂; subst hinv₂; subst hm; subst hn
    simp only [S2Equiv.rebind, C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]
    exact N.ηInv_nat
  εInv_nat := by
    subst hto₁; subst hinv₁; subst hto₂; subst hinv₂; subst hm; subst hn
    simp only [S2Equiv.rebind, C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]
    exact N.εInv_nat

/-- Replace `natTo` and `natInv` of an `S2EquivNat` by propositionally equal 2-cells. -/
def S2EquivNat.replaceNat {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n)
    (natTo' : C.Hom2 (C.comp₁ e₂.to m) (C.comp₁ n e₁.to))
    (natInv' : C.Hom2 (C.comp₁ e₂.inv n) (C.comp₁ m e₁.inv))
    (hTo : natTo' = N.natTo) (hInv : natInv' = N.natInv) :
    S2EquivNat e₁ e₂ m n where
  natTo := natTo'
  natInv := natInv'
  ηInv_nat := by rw [hTo, hInv]; exact N.ηInv_nat
  εInv_nat := by rw [hTo, hInv]; exact N.εInv_nat

private theorem s2_epsInv_nat_whiskerR {C : Strict2Cat} {x₁ y₁ x₂ y₂ z : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n) (w : C.Hom z y₁) :
    C.vcomp (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv w)))
      (C.vcomp (C.hcomp N.natTo (C.id₂ (C.comp₁ e₁.inv w)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to m (C.comp₁ e₁.inv w)).symm)
          (C.vcomp (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ m e₁.inv w)))
            (C.vcomp (C.hcomp (C.id₂ e₂.to) (C.hcomp N.natInv (C.id₂ w)))
              (C.vcomp (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n w).symm))
                (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n w)))
                  (C.vcomp (C.hcomp e₂.εInv (C.id₂ (C.comp₁ n w)))
                    (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n w)).symm)))))))) =
    C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv w)))
      (C.vcomp (C.hcomp (C.id₂ n) (C.hcomp e₁.εInv (C.id₂ w)))
        (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ w).symm))) := by
  have hε := congrArg (fun x => C.hcomp x (C.id₂ w)) N.εInv_nat
  simp only [s2_hcomp_vcomp_left] at hε
  have ha :
      C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv w)) =
      C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv w)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ n (C.comp₁ e₁.to e₁.inv) w))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ n e₁.to e₁.inv)) (C.id₂ w))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ n e₁.to) e₁.inv w).symm))) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [ha]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ n e₁.to) e₁.inv w).symm),
      s2_assoc_whiskerR_symm_nat C N.natTo e₁.inv w]
  simp only [C.vcomp_assoc]
  have hb :
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to m) e₁.inv w).symm)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to m (C.comp₁ e₁.inv w)).symm)
          (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ m e₁.inv w)))) =
      C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.to m e₁.inv).symm) (C.id₂ w))
        (C.eqToHom₂ (C.assoc₁ e₂.to (C.comp₁ m e₁.inv) w).symm) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.to m (C.comp₁ e₁.inv w)).symm),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to m) e₁.inv w).symm),
      hb]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.to (C.comp₁ m e₁.inv) w).symm),
      s2_assoc_symm_nat C (C.id₂ e₂.to) N.natInv (C.id₂ w)]
  simp only [C.vcomp_assoc]
  have hc :
      C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to (C.comp₁ e₂.inv n) w).symm)
        (C.vcomp (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n w).symm))
          (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n w)))) =
      C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv n)) (C.id₂ w))
        (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to e₂.inv) n w).symm) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n w).symm)),
      ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.to (C.comp₁ e₂.inv n) w).symm),
      hc]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to e₂.inv) n w).symm),
      s2_assoc_whiskerR_symm_nat C e₂.εInv n w]
  simp only [C.vcomp_assoc]
  have hd :
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) n w).symm)
        (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n w)).symm) =
      C.hcomp (C.eqToHom₂ (C.id_comp₁ n).symm) (C.id₂ w) := by
    simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [hd, hε]
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n (C.comp₁ e₁.to e₁.inv) w)),
      s2_assoc_nat C (C.id₂ n) e₁.εInv (C.id₂ w)]
  simp only [C.vcomp_assoc]
  have he :
      C.vcomp (C.eqToHom₂ (C.assoc₁ n (C.id₁ y₁) w))
        (C.hcomp (C.eqToHom₂ (C.comp₁_id n).symm) (C.id₂ w)) =
      C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ w).symm) := by
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
  rw [he]

/-- Vertical composition of two `S2EquivNat`s. -/
def S2EquivNat.comp {C : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {d₁ : S2Equiv C y₁ z₁} {d₂ : S2Equiv C y₂ z₂}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    (Nd : S2EquivNat d₁ d₂ n p) (Ne : S2EquivNat e₁ e₂ m n) :
    S2EquivNat (d₁.comp e₁) (d₂.comp e₂) m p where
  natTo := s2CompNat Nd.natTo Ne.natTo
  natInv := s2CompNat Ne.natInv Nd.natInv
  ηInv_nat := by
    change
      C.vcomp (C.eqToHom₂ (C.id_comp₁ m))
        (C.vcomp (C.hcomp (d₂.comp e₂).ηInv (C.id₂ m))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv d₂.inv) (C.comp₁ d₂.to e₂.to) m).symm)) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id m))
        (C.vcomp (C.hcomp (C.id₂ m) (d₁.comp e₁).ηInv)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ e₁.inv d₁.inv) (C.comp₁ d₁.to e₁.to)))
            (C.vcomp (C.hcomp (s2CompNat Ne.natInv Nd.natInv) (C.id₂ (C.comp₁ d₁.to e₁.to)))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv d₂.inv) p (C.comp₁ d₁.to e₁.to)).symm)
                (C.hcomp (C.id₂ (C.comp₁ e₂.inv d₂.inv)) (s2CompNat Nd.natTo Ne.natTo))))))
    dsimp only [S2Equiv.comp]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    have hl1 :
        C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ e₂.to))) (C.id₂ m))
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ e₂.to))) (C.id₂ m))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to e₂.to).symm)) (C.id₂ m))
              (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ d₂.to e₂.to))) (C.id₂ m))
                (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv d₂.inv) (C.comp₁ d₂.to e₂.to) m).symm)))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m).symm)
          (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e₂.to m))))
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ e₂.to m))))
              (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ e₂.to m)).symm))
                (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m))))
                  (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ d₂.to e₂.to) m))))))) := by
      have ha :
          C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ e₂.to))) (C.id₂ m) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m).symm)
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e₂.to m))))
              (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) e₂.to m)))
                (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ (C.id₁ y₂) e₂.to) m)))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [ha]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ (C.id₁ y₂) e₂.to) m)),
          s2_assoc_nat C (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ e₂.to)) (C.id₂ m)]
      simp only [C.vcomp_assoc]
      have hw := congrArg (C.hcomp (C.id₂ e₂.inv))
        (s2_assoc_whiskerR_nat C d₂.ηInv e₂.to m)
      simp only [s2_hcomp_vcomp_right] at hw
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) e₂.to m)))
            (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.hcomp d₂.ηInv (C.id₂ e₂.to)) (C.id₂ m))),
          hw]
      simp only [C.vcomp_assoc]
      have hb :
          C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.inv d₂.to) e₂.to m)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ (C.comp₁ d₂.inv d₂.to) e₂.to) m))
              (C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to e₂.to).symm)) (C.id₂ m))
                (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ d₂.to e₂.to))) (C.id₂ m))
                  (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv d₂.inv) (C.comp₁ d₂.to e₂.to) m).symm)))) =
          C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ e₂.to m)).symm))
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m))))
              (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ d₂.to e₂.to) m)))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [hb]
    rw [hl1]
    rw [← C.vcomp_assoc (C.hcomp e₂.ηInv (C.id₂ m)) (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m).symm),
        ← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ m)),
        Ne.ηInv_nat]
    simp only [C.vcomp_assoc]
    have h_slide_d2 :
        C.vcomp (C.hcomp (C.id₂ e₂.inv) Ne.natTo)
          (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e₂.to m))))
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ e₂.to m))))
              (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ e₂.to m)).symm)))) =
        C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to))))
          (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ n e₁.to))))
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ n e₁.to)).symm))
              (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.hcomp (C.id₂ d₂.to) Ne.natTo))))) := by
      simp only [← s2_hcomp_vcomp_right]
      apply congrArg (C.hcomp (C.id₂ e₂.inv))
      rw [← C.vcomp_assoc Ne.natTo, ← s2_id_comp_nat C Ne.natTo, C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ y₂)) Ne.natTo),
          ← s2_interchange_LR C d₂.ηInv Ne.natTo, C.vcomp_assoc,
          ← s2_assoc_whiskerL_symm_nat C d₂.inv d₂.to Ne.natTo]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ e₂.to m)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e₂.to m)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) Ne.natTo),
        h_slide_d2]
    simp only [C.vcomp_assoc]
    have h_Nd_e1 :
        C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to)))
          (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ n e₁.to)))
            (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ n e₁.to)).symm)) =
        C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ e₁.to)))
          (C.vcomp (C.hcomp (C.id₂ n) (C.hcomp d₁.ηInv (C.id₂ e₁.to)))
            (C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ n d₁.inv (C.comp₁ d₁.to e₁.to)))
                (C.vcomp (C.hcomp Nd.natInv (C.id₂ (C.comp₁ d₁.to e₁.to)))
                  (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv p (C.comp₁ d₁.to e₁.to)).symm)
                    (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)))
                      (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.hcomp Nd.natTo (C.id₂ e₁.to)))
                        (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm))))))))) := by
      have hnd := congrArg (fun x => C.hcomp x (C.id₂ e₁.to)) Nd.ηInv_nat
      simp only [s2_hcomp_vcomp_left] at hnd
      have hL :
          C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to)))
            (C.vcomp (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ n e₁.to)))
              (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ n e₁.to)).symm)) =
          C.vcomp (C.hcomp (C.eqToHom₂ (C.id_comp₁ n)) (C.id₂ e₁.to))
            (C.vcomp (C.hcomp (C.hcomp d₂.ηInv (C.id₂ n)) (C.id₂ e₁.to))
              (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to n).symm) (C.id₂ e₁.to))
                (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ d₂.to n) e₁.to).symm)
                  (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm))))) := by
        have hmid' :
            C.hcomp d₂.ηInv (C.id₂ (C.comp₁ n e₁.to)) =
            C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) n e₁.to))
              (C.vcomp (C.hcomp (C.hcomp d₂.ηInv (C.id₂ n)) (C.id₂ e₁.to))
                (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.inv d₂.to) n e₁.to).symm)) := by
          rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) n e₁.to)),
              s2_assoc_whiskerR_nat C d₂.ηInv n e₁.to,
              C.vcomp_assoc, mate_eqToHom₂_symm_right, C.vcomp_id]
        rw [hmid']
        simp only [C.vcomp_assoc]
        have h1 :
            C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to)))
              (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) n e₁.to)) =
            C.hcomp (C.eqToHom₂ (C.id_comp₁ n)) (C.id₂ e₁.to) := by
          rw [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
        have h2 :
            C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.inv d₂.to) n e₁.to).symm)
              (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to (C.comp₁ n e₁.to)).symm) =
            C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to n).symm) (C.id₂ e₁.to))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ d₂.to n) e₁.to).symm)
                (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm))) := by
          simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
        rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to))), h1, h2]
      rw [hL]
      rw [← C.vcomp_assoc (C.hcomp (C.hcomp d₂.ηInv (C.id₂ n)) (C.id₂ e₁.to))
            (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.inv d₂.to n).symm) (C.id₂ e₁.to)),
          ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.id_comp₁ n)) (C.id₂ e₁.to)),
          hnd]
      simp only [C.vcomp_assoc]
      have h3 :
          C.hcomp (C.eqToHom₂ (C.comp₁_id n)) (C.id₂ e₁.to) =
          C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ e₁.to)))
            (C.eqToHom₂ (C.assoc₁ n (C.id₁ y₁) e₁.to)) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [h3]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n (C.id₁ y₁) e₁.to)),
          s2_assoc_nat C (C.id₂ n) d₁.ηInv (C.id₂ e₁.to)]
      simp only [C.vcomp_assoc]
      have h4 :
          C.vcomp (C.eqToHom₂ (C.assoc₁ n (C.comp₁ d₁.inv d₁.to) e₁.to))
            (C.hcomp (C.eqToHom₂ (C.assoc₁ n d₁.inv d₁.to)) (C.id₂ e₁.to)) =
          C.vcomp (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ n d₁.inv (C.comp₁ d₁.to e₁.to)))
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ n d₁.inv) d₁.to e₁.to))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n (C.comp₁ d₁.inv d₁.to) e₁.to)), h4]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ n d₁.inv) d₁.to e₁.to)),
          s2_assoc_whiskerR_nat C Nd.natInv d₁.to e₁.to]
      simp only [C.vcomp_assoc]
      have h5 :
          C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.inv p) d₁.to e₁.to))
            (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.inv p d₁.to).symm) (C.id₂ e₁.to)) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.inv p (C.comp₁ d₁.to e₁.to)).symm)
            (C.vcomp (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)))
              (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ p d₁.to) e₁.to))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.inv p) d₁.to e₁.to)), h5]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ p d₁.to) e₁.to)),
          s2_assoc_nat C (C.id₂ d₂.inv) Nd.natTo (C.id₂ e₁.to)]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ d₂.to n) e₁.to))
            (C.eqToHom₂ (C.assoc₁ d₂.inv (C.comp₁ d₂.to n) e₁.to).symm),
          mate_eqToHom₂_symm_right, C.id_vcomp]
    have h_Nd_e1' := congrArg (C.hcomp (C.id₂ e₂.inv)) h_Nd_e1
    simp only [s2_hcomp_vcomp_right] at h_Nd_e1'
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.hcomp d₂.ηInv (C.id₂ (C.comp₁ n e₁.to)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n e₁.to)))),
        h_Nd_e1']
    simp only [C.vcomp_assoc]
    let d1Blk :=
      C.vcomp (C.eqToHom₂ (C.id_comp₁ e₁.to))
        (C.vcomp (C.hcomp d₁.ηInv (C.id₂ e₁.to))
          (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm))
    have h_slide_d1 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ m e₁.inv e₁.to))
          (C.vcomp (C.hcomp Ne.natInv (C.id₂ e₁.to))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm)
              (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ e₁.to))))
                (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.hcomp d₁.ηInv (C.id₂ e₁.to))))
                  (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm))))))) =
        C.vcomp (C.hcomp (C.id₂ m) (C.hcomp (C.id₂ e₁.inv) (C.eqToHom₂ (C.id_comp₁ e₁.to))))
          (C.vcomp (C.hcomp (C.id₂ m) (C.hcomp (C.id₂ e₁.inv) (C.hcomp d₁.ηInv (C.id₂ e₁.to))))
            (C.vcomp (C.hcomp (C.id₂ m) (C.hcomp (C.id₂ e₁.inv) (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm)))
              (C.vcomp (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ e₁.inv d₁.inv (C.comp₁ d₁.to e₁.to))))
                (C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ e₁.inv d₁.inv) (C.comp₁ d₁.to e₁.to)))
                  (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv)) (C.id₂ (C.comp₁ d₁.to e₁.to)))
                    (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ m e₁.inv) d₁.inv (C.comp₁ d₁.to e₁.to)).symm)
                      (C.vcomp (C.hcomp Ne.natInv (C.id₂ (C.comp₁ d₁.inv (C.comp₁ d₁.to e₁.to))))
                        (C.eqToHom₂ (C.assoc₁ e₂.inv n (C.comp₁ d₁.inv (C.comp₁ d₁.to e₁.to))).symm)))))))) := by
      have hL :
          C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ e₁.to))))
            (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.hcomp d₁.ηInv (C.id₂ e₁.to))))
              (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ d₁.inv d₁.to e₁.to).symm)))) =
          C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) d1Blk) := by
        simp only [d1Blk, s2_hcomp_vcomp_right]
      rw [hL, s2_assoc_whiskerL_symm_nat C e₂.inv n d1Blk,
          ← C.vcomp_assoc (C.hcomp Ne.natInv (C.id₂ e₁.to)),
          s2_interchange_LR C Ne.natInv d1Blk, C.vcomp_assoc,
          ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m e₁.inv e₁.to)),
          s2_assoc_whiskerL_nat C m e₁.inv d1Blk]
      simp only [d1Blk, s2_hcomp_vcomp_right, C.vcomp_assoc]
      have htail :
          C.eqToHom₂ (C.assoc₁ m e₁.inv (C.comp₁ d₁.inv (C.comp₁ d₁.to e₁.to))) =
          C.vcomp (C.hcomp (C.id₂ m) (C.eqToHom₂ (C.assoc₁ e₁.inv d₁.inv (C.comp₁ d₁.to e₁.to))))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ m (C.comp₁ e₁.inv d₁.inv) (C.comp₁ d₁.to e₁.to)))
              (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv)) (C.id₂ (C.comp₁ d₁.to e₁.to)))
                (C.eqToHom₂ (C.assoc₁ (C.comp₁ m e₁.inv) d₁.inv (C.comp₁ d₁.to e₁.to)).symm))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [htail]
      simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.hcomp d₁.ηInv (C.id₂ e₁.to)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ e₁.to)))),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm),
        ← C.vcomp_assoc (C.hcomp Ne.natInv (C.id₂ e₁.to)),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m e₁.inv e₁.to)),
        h_slide_d1]
    simp only [C.vcomp_assoc]
    unfold s2CompNat
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ m e₁.inv) d₁.inv (C.comp₁ d₁.to e₁.to)).symm),
        s2_assoc_whiskerR_symm_nat C Ne.natInv d₁.inv (C.comp₁ d₁.to e₁.to)]
    simp only [C.vcomp_assoc]
    have hm1 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv n) d₁.inv (C.comp₁ d₁.to e₁.to)).symm)
          (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n (C.comp₁ d₁.inv (C.comp₁ d₁.to e₁.to))).symm)
            (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ n d₁.inv (C.comp₁ d₁.to e₁.to))))) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm) (C.id₂ (C.comp₁ d₁.to e₁.to)))
          (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ n d₁.inv) (C.comp₁ d₁.to e₁.to)).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv n (C.comp₁ d₁.inv (C.comp₁ d₁.to e₁.to))).symm),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv n) d₁.inv (C.comp₁ d₁.to e₁.to)).symm),
        hm1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ n d₁.inv) (C.comp₁ d₁.to e₁.to)).symm),
        s2_assoc_symm_nat C (C.id₂ e₂.inv) Nd.natInv (C.id₂ (C.comp₁ d₁.to e₁.to))]
    simp only [C.vcomp_assoc]
    have hm2 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ d₂.inv p) (C.comp₁ d₁.to e₁.to)).symm)
          (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv p (C.comp₁ d₁.to e₁.to)).symm))
            (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to))))) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p)) (C.id₂ (C.comp₁ d₁.to e₁.to)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.inv d₂.inv) p (C.comp₁ d₁.to e₁.to)).symm)
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ e₂.inv d₂.inv)) (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)))
              (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ p d₁.to) e₁.to)).symm))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.inv p (C.comp₁ d₁.to e₁.to)).symm)),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ d₂.inv p) (C.comp₁ d₁.to e₁.to)).symm),
        hm2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ p d₁.to) e₁.to)).symm),
        s2_assoc_whiskerL_symm_nat C e₂.inv d₂.inv (C.hcomp Nd.natTo (C.id₂ e₁.to))]
    simp only [C.vcomp_assoc]
    have hm3 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ d₂.to n) e₁.to)).symm)
          (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm))) =
        C.vcomp (C.hcomp (C.id₂ (C.comp₁ e₂.inv d₂.inv)) (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm))
          (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ d₂.to (C.comp₁ n e₁.to))).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ d₂.to n) e₁.to)).symm),
        hm3]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ d₂.to (C.comp₁ n e₁.to))).symm),
        s2_assoc_whiskerL_symm_nat C e₂.inv d₂.inv (C.hcomp (C.id₂ d₂.to) Ne.natTo)]
    simp only [C.vcomp_assoc]
    have hm4 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ d₂.to (C.comp₁ e₂.to m))).symm)
          (C.vcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp (C.id₂ d₂.inv) (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m))))
            (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv (C.comp₁ (C.comp₁ d₂.to e₂.to) m)))) =
        C.hcomp (C.id₂ (C.comp₁ e₂.inv d₂.inv)) (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [hm4]
  εInv_nat := by
    change
      C.vcomp (C.eqToHom₂ (C.assoc₁ p (C.comp₁ d₁.to e₁.to) (C.comp₁ e₁.inv d₁.inv)))
        (C.vcomp (C.hcomp (s2CompNat Nd.natTo Ne.natTo) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) m (C.comp₁ e₁.inv d₁.inv)).symm)
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (s2CompNat Ne.natInv Nd.natInv))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) (C.comp₁ e₂.inv d₂.inv) p))
                (C.vcomp (C.hcomp (d₂.comp e₂).εInv (C.id₂ p))
                  (C.eqToHom₂ (C.id_comp₁ p).symm)))))) =
      C.vcomp (C.hcomp (C.id₂ p) (d₁.comp e₁).εInv)
        (C.eqToHom₂ (C.comp₁_id p).symm)
    dsimp only [S2Equiv.comp, s2CompNat]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    have h_bot :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) (C.comp₁ e₂.inv d₂.inv) p))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ e₂.inv d₂.inv)).symm) (C.id₂ p))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv d₂.inv))) (C.id₂ p))
              (C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ d₂.inv))) (C.id₂ p))
                (C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ d₂.inv).symm)) (C.id₂ p))
                  (C.vcomp (C.hcomp d₂.εInv (C.id₂ p)) (C.eqToHom₂ (C.id_comp₁ p).symm)))))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm)
          (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p).symm)))
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ d₂.inv p))))
              (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ d₂.inv p))))
                (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ d₂.inv p)).symm))
                  (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to d₂.inv p))
                    (C.vcomp (C.hcomp d₂.εInv (C.id₂ p)) (C.eqToHom₂ (C.id_comp₁ p).symm))))))) := by
      have ha :
          C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) (C.comp₁ e₂.inv d₂.inv) p))
            (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ e₂.inv d₂.inv)).symm) (C.id₂ p))
              (C.hcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv d₂.inv))) (C.id₂ p))) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm)
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p).symm)))
              (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ d₂.inv p))))
                (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to e₂.inv) d₂.inv p)))
                  (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ (C.comp₁ e₂.to e₂.inv) d₂.inv) p))))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ e₂.inv d₂.inv)).symm) (C.id₂ p)),
          ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) (C.comp₁ e₂.inv d₂.inv) p)),
          ha]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ (C.comp₁ e₂.to e₂.inv) d₂.inv) p)),
          s2_assoc_nat C (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ d₂.inv)) (C.id₂ p)]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₂.to e₂.inv) d₂.inv p))),
          ← s2_hcomp_vcomp_right,
          s2_assoc_whiskerR_nat C e₂.εInv d₂.inv p,
          s2_hcomp_vcomp_right]
      simp only [C.vcomp_assoc]
      have hb :
          C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) d₂.inv p)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ (C.id₁ y₂) d₂.inv) p))
              (C.hcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ d₂.inv).symm)) (C.id₂ p))) =
          C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ d₂.inv p)).symm))
            (C.eqToHom₂ (C.assoc₁ d₂.to d₂.inv p)) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ (C.id₁ y₂) d₂.inv) p)),
          ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ (C.id₁ y₂) d₂.inv p))),
          hb]
      simp only [C.vcomp_assoc]
    rw [h_bot]
    have h_mid_e2 :
        C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp Ne.natInv (C.id₂ d₁.inv)))
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm))
              (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp (C.id₂ e₂.inv) Nd.natInv))
                (C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p)))
                  (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm)
                    (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p).symm)))
                      (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ d₂.inv p))))
                        (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ d₂.inv p))))
                          (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ d₂.inv p)).symm)))))))))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ m (C.comp₁ e₁.inv d₁.inv))).symm)
          (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv))))
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.hcomp Ne.natInv (C.id₂ d₁.inv))))
              (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm)))
                (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n d₁.inv))))
                  (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ n d₁.inv))))
                    (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n d₁.inv)).symm))
                      (C.hcomp (C.id₂ d₂.to) Nd.natInv))))))) := by
      have h1 :
          C.vcomp (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm)
              (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p).symm)))) =
          C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ e₂.inv (C.comp₁ d₂.inv p))).symm := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm),
          ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p))),
          h1]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp (C.id₂ e₂.inv) Nd.natInv)),
          ← s2_assoc_whiskerL_symm_nat C d₂.to e₂.to (C.hcomp (C.id₂ e₂.inv) Nd.natInv)]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm)),
          ← s2_assoc_whiskerL_symm_nat C d₂.to e₂.to (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm)]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp Ne.natInv (C.id₂ d₁.inv))),
          ← s2_assoc_whiskerL_symm_nat C d₂.to e₂.to (C.hcomp Ne.natInv (C.id₂ d₁.inv))]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv))),
          ← s2_assoc_whiskerL_symm_nat C d₂.to e₂.to (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv))]
      simp only [C.vcomp_assoc]
      have h_slide :
          C.vcomp (C.hcomp (C.id₂ e₂.to) (C.hcomp (C.id₂ e₂.inv) Nd.natInv))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ d₂.inv p)))
              (C.vcomp (C.hcomp e₂.εInv (C.id₂ (C.comp₁ d₂.inv p)))
                (C.eqToHom₂ (C.id_comp₁ (C.comp₁ d₂.inv p)).symm))) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n d₁.inv)))
            (C.vcomp (C.hcomp e₂.εInv (C.id₂ (C.comp₁ n d₁.inv)))
              (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n d₁.inv)).symm) Nd.natInv)) := by
        rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.to) (C.hcomp (C.id₂ e₂.inv) Nd.natInv)),
            ← s2_assoc_whiskerL_nat C e₂.to e₂.inv Nd.natInv, C.vcomp_assoc,
            ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ e₂.to e₂.inv)) Nd.natInv),
            ← s2_interchange_LR C e₂.εInv Nd.natInv, C.vcomp_assoc,
            ← s2_id_comp_symm_nat C Nd.natInv]
      have h_slide' := congrArg (C.hcomp (C.id₂ d₂.to)) h_slide
      simp only [s2_hcomp_vcomp_right] at h_slide'
      rw [h_slide']
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ d₂.inv p)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ d₂.inv p)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p).symm))),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ (C.comp₁ e₂.inv d₂.inv) p)).symm),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv d₂.inv p))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp (C.id₂ e₂.inv) Nd.natInv)),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm)),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.hcomp Ne.natInv (C.id₂ d₁.inv))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ d₂.to e₂.to)) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv))),
        h_mid_e2]
    simp only [C.vcomp_assoc]
    have h_Ne_d1 :
        C.vcomp (C.hcomp (C.hcomp (C.id₂ d₂.to) Ne.natTo) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) m (C.comp₁ e₁.inv d₁.inv)).symm)
              (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ m (C.comp₁ e₁.inv d₁.inv))).symm)
                (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv))))
                  (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.hcomp Ne.natInv (C.id₂ d₁.inv))))
                    (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm)))
                      (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n d₁.inv))))
                        (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ n d₁.inv))))
                          (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n d₁.inv)).symm)))))))))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ n e₁.to) (C.comp₁ e₁.inv d₁.inv)).symm)
          (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))))
              (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.hcomp e₁.εInv (C.id₂ d₁.inv))))
                (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)))))) := by
      have hpull :
          C.hcomp (C.hcomp (C.id₂ d₂.to) Ne.natTo) (C.id₂ (C.comp₁ e₁.inv d₁.inv)) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ n e₁.to) (C.comp₁ e₁.inv d₁.inv)).symm)
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp Ne.natTo (C.id₂ (C.comp₁ e₁.inv d₁.inv))))
              (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ e₂.to m) (C.comp₁ e₁.inv d₁.inv)))) := by
        rw [← s2_assoc_nat C (C.id₂ d₂.to) Ne.natTo (C.id₂ (C.comp₁ e₁.inv d₁.inv)),
            ← C.vcomp_assoc, mate_eqToHom₂_symm_left, C.id_vcomp]
      rw [hpull]
      simp only [C.vcomp_assoc]
      have hglue :
          C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ e₂.to m) (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) m (C.comp₁ e₁.inv d₁.inv)).symm)
                (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ m (C.comp₁ e₁.inv d₁.inv))).symm))) =
          C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to m (C.comp₁ e₁.inv d₁.inv)).symm) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) m (C.comp₁ e₁.inv d₁.inv)).symm),
          ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m)) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
          ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ e₂.to m) (C.comp₁ e₁.inv d₁.inv))),
          hglue]
      have hne := congrArg (C.hcomp (C.id₂ d₂.to)) (s2_epsInv_nat_whiskerR Ne d₁.inv)
      simp only [s2_hcomp_vcomp_right] at hne
      have hne' := congrArg (C.vcomp (C.hcomp (C.id₂ d₂.to)
        (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))) hne
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))
            (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)))),
          ← s2_hcomp_vcomp_right, mate_eqToHom₂_symm_left, C.hcomp_id, C.id_vcomp] at hne'
      rw [hne']
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp e₂.εInv (C.id₂ (C.comp₁ n d₁.inv)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv (C.comp₁ n d₁.inv)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ e₂.inv n d₁.inv).symm))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.hcomp Ne.natInv (C.id₂ d₁.inv)))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ e₂.to) (C.eqToHom₂ (C.assoc₁ m e₁.inv d₁.inv)))),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to (C.comp₁ m (C.comp₁ e₁.inv d₁.inv))).symm),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to e₂.to) m (C.comp₁ e₁.inv d₁.inv)).symm),
        ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to e₂.to m)) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
        ← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ d₂.to) Ne.natTo) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
        h_Ne_d1]
    let e1Blk :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))
        (C.vcomp (C.hcomp e₁.εInv (C.id₂ d₁.inv))
          (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm))
    have h_slide_e1 :
        C.vcomp (C.hcomp (C.hcomp Nd.natTo (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ n e₁.to) (C.comp₁ e₁.inv d₁.inv)).symm)
              (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))
                (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))))
                  (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.hcomp e₁.εInv (C.id₂ d₁.inv))))
                    (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)))))))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ p d₁.to) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm)
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv)))
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.hcomp e₁.εInv (C.id₂ d₁.inv)))
              (C.vcomp (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm))
                (C.vcomp (C.hcomp Nd.natTo (C.id₂ d₁.inv))
                  (C.eqToHom₂ (C.assoc₁ d₂.to n d₁.inv).symm))))) := by
      have hR :
          C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))))
            (C.vcomp (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.hcomp e₁.εInv (C.id₂ d₁.inv))))
              (C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)))) =
          C.hcomp (C.id₂ d₂.to) (C.hcomp (C.id₂ n) e1Blk) := by
        simp only [e1Blk, s2_hcomp_vcomp_right]
      rw [hR]
      have hg :
          C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ n e₁.to) (C.comp₁ e₁.inv d₁.inv)).symm)
              (C.hcomp (C.id₂ d₂.to) (C.eqToHom₂ (C.assoc₁ n e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to n) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm)
            (C.eqToHom₂ (C.assoc₁ d₂.to n (C.comp₁ e₁.to (C.comp₁ e₁.inv d₁.inv))).symm) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ d₂.to (C.comp₁ n e₁.to) (C.comp₁ e₁.inv d₁.inv)).symm),
          ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
          hg]
      simp only [C.vcomp_assoc]
      rw [s2_assoc_whiskerL_symm_nat C d₂.to n e1Blk,
          ← C.vcomp_assoc (C.hcomp (C.hcomp Nd.natTo (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ d₂.to n) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm),
          ← s2_assoc_whiskerR_symm_nat C Nd.natTo e₁.to (C.comp₁ e₁.inv d₁.inv),
          C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp Nd.natTo (C.id₂ (C.comp₁ e₁.to (C.comp₁ e₁.inv d₁.inv)))),
          s2_interchange_LR C Nd.natTo e1Blk]
      simp only [e1Blk, s2_hcomp_vcomp_right, C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ d₂.to n e₁.to).symm) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
        ← C.vcomp_assoc (C.hcomp (C.hcomp Nd.natTo (C.id₂ e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
        h_slide_e1]
    simp only [C.vcomp_assoc]
    have h_top_e1 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ p (C.comp₁ d₁.to e₁.to) (C.comp₁ e₁.inv d₁.inv)))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ p d₁.to) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm)
              (C.vcomp (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv)))
                (C.vcomp (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.hcomp e₁.εInv (C.id₂ d₁.inv)))
                  (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)))))) =
        C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.assoc₁ d₁.to e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))
          (C.vcomp (C.hcomp (C.id₂ p) (C.hcomp (C.id₂ d₁.to) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))))
            (C.vcomp (C.hcomp (C.id₂ p) (C.hcomp (C.id₂ d₁.to) (C.hcomp e₁.εInv (C.id₂ d₁.inv))))
              (C.vcomp (C.hcomp (C.id₂ p) (C.hcomp (C.id₂ d₁.to) (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)))
                (C.eqToHom₂ (C.assoc₁ p d₁.to d₁.inv))))) := by
      have ha :
          C.vcomp (C.eqToHom₂ (C.assoc₁ p (C.comp₁ d₁.to e₁.to) (C.comp₁ e₁.inv d₁.inv)))
            (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv)))
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ p d₁.to) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm)) =
          C.vcomp (C.hcomp (C.id₂ p) (C.eqToHom₂ (C.assoc₁ d₁.to e₁.to (C.comp₁ e₁.inv d₁.inv)).symm))
            (C.eqToHom₂ (C.assoc₁ p d₁.to (C.comp₁ e₁.to (C.comp₁ e₁.inv d₁.inv)))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
          ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p (C.comp₁ d₁.to e₁.to) (C.comp₁ e₁.inv d₁.inv))),
          ha]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p d₁.to (C.comp₁ e₁.to (C.comp₁ e₁.inv d₁.inv)))),
          s2_assoc_whiskerL_nat C p d₁.to (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p d₁.to (C.comp₁ (C.comp₁ e₁.to e₁.inv) d₁.inv))),
          s2_assoc_whiskerL_nat C p d₁.to (C.hcomp e₁.εInv (C.id₂ d₁.inv))]
      simp only [C.vcomp_assoc]
      rw [s2_assoc_whiskerL_nat C p d₁.to (C.eqToHom₂ (C.id_comp₁ d₁.inv).symm)]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.hcomp e₁.εInv (C.id₂ d₁.inv))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ p d₁.to)) (C.eqToHom₂ (C.assoc₁ e₁.to e₁.inv d₁.inv))),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ p d₁.to) e₁.to (C.comp₁ e₁.inv d₁.inv)).symm),
        ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ p d₁.to e₁.to)) (C.id₂ (C.comp₁ e₁.inv d₁.inv))),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ p (C.comp₁ d₁.to e₁.to) (C.comp₁ e₁.inv d₁.inv))),
        h_top_e1]
    simp only [C.vcomp_assoc]
    rw [Nd.εInv_nat]

/-- Horizontal pasting of two `S2EquivNat` squares along `m₂ • m₁` and `n₂ • n₁`. -/
def S2EquivNat.hcomp {C : Strict2Cat} {x₁ y₁ x₂ y₂ x₃ y₃ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂} {e₃ : S2Equiv C x₃ y₃}
    {m₂ : C.Hom x₂ x₃} {n₂ : C.Hom y₂ y₃}
    {m₁ : C.Hom x₁ x₂} {n₁ : C.Hom y₁ y₂}
    (N₂ : S2EquivNat e₂ e₃ m₂ n₂) (N₁ : S2EquivNat e₁ e₂ m₁ n₁) :
    S2EquivNat e₁ e₃ (C.comp₁ m₂ m₁) (C.comp₁ n₂ n₁) where
  natTo :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ n₁ e₁.to).symm)
      (C.vcomp (C.hcomp (C.id₂ n₂) N₁.natTo)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ e₂.to m₁))
          (C.vcomp (C.hcomp N₂.natTo (C.id₂ m₁))
            (C.eqToHom₂ (C.assoc₁ e₃.to m₂ m₁).symm))))
  natInv :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ m₁ e₁.inv).symm)
      (C.vcomp (C.hcomp (C.id₂ m₂) N₁.natInv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv n₁))
          (C.vcomp (C.hcomp N₂.natInv (C.id₂ n₁))
            (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ n₁).symm))))
  ηInv_nat := by
    have hL :
        C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ m₂ m₁)))
          (C.vcomp (C.hcomp e₃.ηInv (C.id₂ (C.comp₁ m₂ m₁)))
            (C.eqToHom₂ (C.assoc₁ e₃.inv e₃.to (C.comp₁ m₂ m₁)).symm)) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.id_comp₁ m₂)) (C.id₂ m₁))
          (C.vcomp (C.hcomp (C.hcomp e₃.ηInv (C.id₂ m₂)) (C.id₂ m₁))
            (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv e₃.to m₂).symm) (C.id₂ m₁))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ e₃.to m₂) m₁).symm)
                (C.hcomp (C.id₂ e₃.inv) (C.eqToHom₂ (C.assoc₁ e₃.to m₂ m₁).symm))))) := by
      have hm :
          C.hcomp e₃.ηInv (C.id₂ (C.comp₁ m₂ m₁)) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ x₃) m₂ m₁))
            (C.vcomp (C.hcomp (C.hcomp e₃.ηInv (C.id₂ m₂)) (C.id₂ m₁))
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv e₃.to) m₂ m₁).symm)) := by
        rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.id₁ x₃) m₂ m₁)),
            s2_assoc_whiskerR_nat C e₃.ηInv m₂ m₁,
            C.vcomp_assoc, mate_eqToHom₂_symm_right, C.vcomp_id]
      rw [hm]
      simp only [C.vcomp_assoc]
      have h1 :
          C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ m₂ m₁)))
            (C.eqToHom₂ (C.assoc₁ (C.id₁ x₃) m₂ m₁)) =
          C.hcomp (C.eqToHom₂ (C.id_comp₁ m₂)) (C.id₂ m₁) := by
        rw [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      have h2 :
          C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv e₃.to) m₂ m₁).symm)
            (C.eqToHom₂ (C.assoc₁ e₃.inv e₃.to (C.comp₁ m₂ m₁)).symm) =
          C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv e₃.to m₂).symm) (C.id₂ m₁))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ e₃.to m₂) m₁).symm)
              (C.hcomp (C.id₂ e₃.inv) (C.eqToHom₂ (C.assoc₁ e₃.to m₂ m₁).symm))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ (C.comp₁ m₂ m₁))), h1, h2]
    rw [hL]
    have hN2 := congrArg (fun x => C.hcomp x (C.id₂ m₁)) N₂.ηInv_nat
    simp only [s2_hcomp_vcomp_left] at hN2
    rw [← C.vcomp_assoc (C.hcomp (C.hcomp e₃.ηInv (C.id₂ m₂)) (C.id₂ m₁))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv e₃.to m₂).symm) (C.id₂ m₁)),
        ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.id_comp₁ m₂)) (C.id₂ m₁)),
        hN2]
    simp only [C.vcomp_assoc]
    have h3 :
        C.hcomp (C.eqToHom₂ (C.comp₁_id m₂)) (C.id₂ m₁) =
        C.vcomp (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.id_comp₁ m₁)))
          (C.eqToHom₂ (C.assoc₁ m₂ (C.id₁ x₂) m₁)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [h3]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ (C.id₁ x₂) m₁)),
        s2_assoc_nat C (C.id₂ m₂) e₂.ηInv (C.id₂ m₁)]
    simp only [C.vcomp_assoc]
    have h4 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ e₂.inv e₂.to) m₁))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv e₂.to)) (C.id₂ m₁)) =
        C.vcomp (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m₁).symm))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv (C.comp₁ e₂.to m₁)))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ m₂ e₂.inv) e₂.to m₁))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ e₂.inv e₂.to) m₁)), h4]
    simp only [C.vcomp_assoc]
    have hN1 := congrArg (C.hcomp (C.id₂ m₂)) N₁.ηInv_nat
    simp only [s2_hcomp_vcomp_right] at hN1
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ m₂) (C.hcomp e₂.ηInv (C.id₂ m₁)))
          (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.assoc₁ e₂.inv e₂.to m₁).symm)),
        ← C.vcomp_assoc (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.id_comp₁ m₁))),
        hN1]
    simp only [C.vcomp_assoc]
    have h5 :
        C.vcomp (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.comp₁_id m₁)))
          (C.hcomp (C.id₂ m₂) (C.hcomp (C.id₂ m₁) e₁.ηInv)) =
        C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ m₂ m₁)))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ m₂ m₁)) e₁.ηInv)
            (C.eqToHom₂ (C.assoc₁ m₂ m₁ (C.comp₁ e₁.inv e₁.to)).symm)) := by
      have ha :
          C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.comp₁_id m₁)) =
          C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ m₂ m₁)))
            (C.eqToHom₂ (C.assoc₁ m₂ m₁ (C.id₁ x₁)).symm) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
      rw [ha, C.vcomp_assoc, s2_assoc_whiskerL_symm_nat C m₂ m₁ e₁.ηInv]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.comp₁_id m₁)))
          (C.hcomp (C.id₂ m₂) (C.hcomp (C.id₂ m₁) e₁.ηInv)),
        h5]
    simp only [C.vcomp_assoc]
    have h6 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ m₁ (C.comp₁ e₁.inv e₁.to)).symm)
          (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.assoc₁ m₁ e₁.inv e₁.to))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ m₂ m₁) e₁.inv e₁.to))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ m₂ m₁ e₁.inv).symm) (C.id₂ e₁.to))
            (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ m₁ e₁.inv) e₁.to).symm)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ m₁ (C.comp₁ e₁.inv e₁.to)).symm), h6]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ m₁ e₁.inv) e₁.to).symm),
        s2_assoc_symm_nat C (C.id₂ m₂) N₁.natInv (C.id₂ e₁.to)]
    simp only [C.vcomp_assoc]
    have h7 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ e₂.inv n₁) e₁.to).symm)
          (C.hcomp (C.id₂ m₂) (C.eqToHom₂ (C.assoc₁ e₂.inv n₁ e₁.to).symm)) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv n₁)) (C.id₂ e₁.to))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ m₂ e₂.inv) n₁ e₁.to).symm)
            (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv (C.comp₁ n₁ e₁.to)).symm)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ (C.comp₁ e₂.inv n₁) e₁.to).symm), h7]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv (C.comp₁ n₁ e₁.to)).symm),
        s2_assoc_whiskerL_symm_nat C m₂ e₂.inv N₁.natTo]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv (C.comp₁ e₂.to m₁)).symm)
          (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv (C.comp₁ e₂.to m₁))),
        mate_eqToHom₂_symm_left, C.id_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ m₂ e₂.inv) e₂.to m₁))
          (C.hcomp (C.hcomp N₂.natInv (C.id₂ e₂.to)) (C.id₂ m₁)),
        s2_assoc_whiskerR_nat C N₂.natInv e₂.to m₁]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ m₂ e₂.inv)) N₁.natTo)
          (C.hcomp N₂.natInv (C.id₂ (C.comp₁ e₂.to m₁))),
        ← s2_interchange_LR C N₂.natInv N₁.natTo]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ m₂ e₂.inv) n₁ e₁.to).symm)
          (C.hcomp N₂.natInv (C.id₂ (C.comp₁ n₁ e₁.to))),
        s2_assoc_whiskerR_symm_nat C N₂.natInv n₁ e₁.to]
    simp only [C.vcomp_assoc]
    have h8 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv n₂) n₁ e₁.to).symm)
          (C.hcomp (C.id₂ (C.comp₁ e₃.inv n₂)) N₁.natTo) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ n₁).symm) (C.id₂ e₁.to))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ n₂ n₁) e₁.to).symm)
            (C.vcomp (C.hcomp (C.id₂ e₃.inv) (C.eqToHom₂ (C.assoc₁ n₂ n₁ e₁.to).symm))
              (C.vcomp (C.hcomp (C.id₂ e₃.inv) (C.hcomp (C.id₂ n₂) N₁.natTo))
                (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ (C.comp₁ e₂.to m₁)))))) := by
      have ha :
          C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv n₂) n₁ e₁.to).symm =
          C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ n₁).symm) (C.id₂ e₁.to))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ n₂ n₁) e₁.to).symm)
              (C.vcomp (C.hcomp (C.id₂ e₃.inv) (C.eqToHom₂ (C.assoc₁ n₂ n₁ e₁.to).symm))
                (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ (C.comp₁ n₁ e₁.to))))) := by
        simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
      rw [ha]
      simp only [C.vcomp_assoc]
      rw [s2_assoc_whiskerL_nat C e₃.inv n₂ N₁.natTo]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv n₂) n₁ e₁.to).symm)
          (C.hcomp (C.id₂ (C.comp₁ e₃.inv n₂)) N₁.natTo),
        h8]
    simp only [C.vcomp_assoc]
    have h9 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ (C.comp₁ e₂.to m₁)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv n₂) e₂.to m₁))
            (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ e₂.to).symm) (C.id₂ m₁))) =
        C.vcomp (C.hcomp (C.id₂ e₃.inv) (C.eqToHom₂ (C.assoc₁ n₂ e₂.to m₁)))
          (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ n₂ e₂.to) m₁)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv n₂) e₂.to m₁))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ e₂.to).symm) (C.id₂ m₁)),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ (C.comp₁ e₂.to m₁))),
        h9]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ n₂ e₂.to) m₁))
          (C.hcomp (C.hcomp (C.id₂ e₃.inv) N₂.natTo) (C.id₂ m₁)),
        s2_assoc_nat C (C.id₂ e₃.inv) N₂.natTo (C.id₂ m₁)]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ e₃.to m₂) m₁))
          (C.eqToHom₂ (C.assoc₁ e₃.inv (C.comp₁ e₃.to m₂) m₁).symm),
        mate_eqToHom₂_symm_right, C.id_vcomp]
  εInv_nat := by
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    have h1 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ n₂ n₁) e₁.to e₁.inv))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ n₂ n₁ e₁.to).symm) (C.id₂ e₁.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ n₁ (C.comp₁ e₁.to e₁.inv)).symm)
          (C.vcomp (C.hcomp (C.id₂ n₂) (C.eqToHom₂ (C.assoc₁ n₁ e₁.to e₁.inv)))
            (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ n₁ e₁.to) e₁.inv))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ n₂ n₁) e₁.to e₁.inv)), h1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ n₁ e₁.to) e₁.inv))
          (C.hcomp (C.hcomp (C.id₂ n₂) N₁.natTo) (C.id₂ e₁.inv)),
        s2_assoc_nat C (C.id₂ n₂) N₁.natTo (C.id₂ e₁.inv)]
    simp only [C.vcomp_assoc]
    have h2 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ e₂.to m₁) e₁.inv))
          (C.hcomp (C.eqToHom₂ (C.assoc₁ n₂ e₂.to m₁)) (C.id₂ e₁.inv)) =
        C.vcomp (C.hcomp (C.id₂ n₂) (C.eqToHom₂ (C.assoc₁ e₂.to m₁ e₁.inv).symm))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ e₂.to (C.comp₁ m₁ e₁.inv)))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ n₂ e₂.to) m₁ e₁.inv))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ e₂.to m₁) e₁.inv)), h2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ n₂ e₂.to) m₁ e₁.inv))
          (C.hcomp (C.hcomp N₂.natTo (C.id₂ m₁)) (C.id₂ e₁.inv)),
        s2_assoc_whiskerR_nat C N₂.natTo m₁ e₁.inv]
    simp only [C.vcomp_assoc]
    have h3 :
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.to m₂ m₁).symm) (C.id₂ e₁.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ m₂ m₁) e₁.inv).symm)
            (C.hcomp (C.id₂ e₃.to) (C.eqToHom₂ (C.assoc₁ m₂ m₁ e₁.inv).symm))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to m₂) m₁ e₁.inv).symm)
          (C.eqToHom₂ (C.assoc₁ e₃.to m₂ (C.comp₁ m₁ e₁.inv)).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ m₂ m₁) e₁.inv).symm)
          (C.hcomp (C.id₂ e₃.to) (C.eqToHom₂ (C.assoc₁ m₂ m₁ e₁.inv).symm)),
        ← C.vcomp_assoc (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.to m₂ m₁).symm) (C.id₂ e₁.inv)),
        h3]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to m₂) m₁ e₁.inv))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to m₂) m₁ e₁.inv).symm),
        mate_eqToHom₂_symm_right, C.id_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.to m₂ (C.comp₁ m₁ e₁.inv)).symm)
          (C.hcomp (C.id₂ e₃.to) (C.hcomp (C.id₂ m₂) N₁.natInv)),
        s2_assoc_whiskerL_symm_nat C e₃.to m₂ N₁.natInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp N₂.natTo (C.id₂ (C.comp₁ m₁ e₁.inv)))
          (C.hcomp (C.id₂ (C.comp₁ e₃.to m₂)) N₁.natInv),
        s2_interchange_LR C N₂.natTo N₁.natInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ e₂.to (C.comp₁ m₁ e₁.inv)))
          (C.hcomp (C.id₂ (C.comp₁ n₂ e₂.to)) N₁.natInv),
        s2_assoc_whiskerL_nat C n₂ e₂.to N₁.natInv]
    simp only [C.vcomp_assoc]
    have h4 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.to m₂ (C.comp₁ e₂.inv n₁)).symm)
          (C.hcomp (C.id₂ e₃.to) (C.eqToHom₂ (C.assoc₁ m₂ e₂.inv n₁))) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to m₂) e₂.inv n₁))
          (C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.to m₂ e₂.inv).symm) (C.id₂ n₁))
            (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ m₂ e₂.inv) n₁).symm)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.to m₂ (C.comp₁ e₂.inv n₁)).symm), h4]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp N₂.natTo (C.id₂ (C.comp₁ e₂.inv n₁)))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to m₂) e₂.inv n₁)),
        ← s2_assoc_whiskerR_nat C N₂.natTo e₂.inv n₁]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ m₂ e₂.inv) n₁).symm)
          (C.hcomp (C.id₂ e₃.to) (C.hcomp N₂.natInv (C.id₂ n₁))),
        s2_assoc_symm_nat C (C.id₂ e₃.to) N₂.natInv (C.id₂ n₁)]
    simp only [C.vcomp_assoc]
    have h5 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ e₃.inv n₂) n₁).symm)
          (C.vcomp (C.hcomp (C.id₂ e₃.to) (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ n₁).symm))
            (C.eqToHom₂ (C.assoc₁ e₃.to e₃.inv (C.comp₁ n₂ n₁)))) =
        C.vcomp (C.hcomp (C.eqToHom₂ (C.assoc₁ e₃.to e₃.inv n₂)) (C.id₂ n₁))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to e₃.inv) n₂ n₁).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₃.to) (C.eqToHom₂ (C.assoc₁ e₃.inv n₂ n₁).symm)),
        ← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ e₃.to (C.comp₁ e₃.inv n₂) n₁).symm),
        h5]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.to e₃.inv) n₂ n₁).symm)
          (C.hcomp e₃.εInv (C.id₂ (C.comp₁ n₂ n₁))),
        s2_assoc_whiskerR_symm_nat C e₃.εInv n₂ n₁]
    simp only [C.vcomp_assoc]
    have h6 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y₃) n₂ n₁).symm)
          (C.eqToHom₂ (C.id_comp₁ (C.comp₁ n₂ n₁)).symm) =
        C.hcomp (C.eqToHom₂ (C.id_comp₁ n₂).symm) (C.id₂ n₁) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [h6]
    have h7 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ e₂.to (C.comp₁ e₂.inv n₁)))
          (C.eqToHom₂ (C.assoc₁ (C.comp₁ n₂ e₂.to) e₂.inv n₁)) =
        C.vcomp (C.hcomp (C.id₂ n₂) (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv n₁)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ e₂.to e₂.inv) n₁))
            (C.hcomp (C.eqToHom₂ (C.assoc₁ n₂ e₂.to e₂.inv)) (C.id₂ n₁))) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ e₂.to (C.comp₁ e₂.inv n₁))), h7]
    simp only [C.vcomp_assoc]
    have hN2 := congrArg (fun x => C.hcomp x (C.id₂ n₁)) N₂.εInv_nat
    simp only [s2_hcomp_vcomp_left] at hN2
    rw [hN2]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ (C.comp₁ e₂.to e₂.inv) n₁))
          (C.hcomp (C.hcomp (C.id₂ n₂) e₂.εInv) (C.id₂ n₁)),
        s2_assoc_nat C (C.id₂ n₂) e₂.εInv (C.id₂ n₁)]
    simp only [C.vcomp_assoc]
    have h8 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ (C.id₁ y₂) n₁))
          (C.hcomp (C.eqToHom₂ (C.comp₁_id n₂).symm) (C.id₂ n₁)) =
        C.hcomp (C.id₂ n₂) (C.eqToHom₂ (C.id_comp₁ n₁).symm) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [h8]
    have hN1 := congrArg (C.hcomp (C.id₂ n₂)) N₁.εInv_nat
    simp only [s2_hcomp_vcomp_right] at hN1
    rw [hN1]
    rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n₂ n₁ (C.comp₁ e₁.to e₁.inv)).symm)
          (C.hcomp (C.id₂ n₂) (C.hcomp (C.id₂ n₁) e₁.εInv)),
        s2_assoc_whiskerL_symm_nat C n₂ n₁ e₁.εInv,
        C.vcomp_assoc]
    have h9 :
        C.vcomp (C.eqToHom₂ (C.assoc₁ n₂ n₁ (C.id₁ y₁)).symm)
          (C.hcomp (C.id₂ n₂) (C.eqToHom₂ (C.comp₁_id n₁).symm)) =
        C.eqToHom₂ (C.comp₁_id (C.comp₁ n₂ n₁)).symm := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [h9]

/-! ### Gray-category whiskering of `S2EquivNat` -/

private theorem s2_eqToHom₂_vcomp_right (C : Strict2Cat) {a b : C.Obj} {f g h k : C.Hom a b}
    (p : f = g) (q : g = h) (α : C.Hom2 k f) :
    C.vcomp (C.eqToHom₂ q) (C.vcomp (C.eqToHom₂ p) α) =
      C.vcomp (C.eqToHom₂ (p.trans q)) α := by
  rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp]

private theorem gray_whiskerR₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} (p : β₁ = β₂) (f : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).eqToHom₂ p) f =
      (G.hom a c).eqToHom₂ (congrArg (fun x => G.whiskerR₂ x f) p) := by
  subst p; exact G.whiskerR₃_id β₁ f

private theorem gray_whiskerL₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (k : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂} (p : α₁ = α₂) :
    G.whiskerL₃ k ((G.hom a b).eqToHom₂ p) =
      (G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ k) p) := by
  subst p; exact G.whiskerL₃_id k α₁

private theorem gray_whiskerR₃_hcomp' (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c}
    {β₁ β₂ : G.Hom₂ g₂ g₃} {α₁ α₂ : G.Hom₂ g₁ g₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) (f : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Φ f))
          ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
  have h := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm))
    (G.whiskerR₃_hcomp Ψ Φ f)
  rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h
  exact h

private theorem gray_whiskerL₃_hcomp' (G : GrayCategory) {a b c : G.Obj}
    (k : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ f₂ f₃} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    G.whiskerL₃ k ((G.hom a b).hcomp Ψ Φ) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₂ α₂).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ k Ψ) (G.whiskerL₃ k Φ))
          ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₁ α₁))) := by
  have h := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k β₂ α₂).symm))
    (G.whiskerL₃_hcomp k Ψ Φ)
  rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h
  exact h

/-- Right-whisker an `S2EquivNat` by a 1-cell `f` in a `GrayCategory`. -/
def S2EquivNat.whiskerR_id {G : GrayCategory} {a b c : G.Obj}
    {x₁ y₁ x₂ y₂ : G.Hom₁ b c}
    {e₁ : S2Equiv (G.hom b c) x₁ y₁} {e₂ : S2Equiv (G.hom b c) x₂ y₂}
    {m : G.Hom₂ x₁ x₂} {n : G.Hom₂ y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n) (f : G.Hom₁ a b) :
    S2EquivNat (e₁.whiskerR_gray f) (e₂.whiskerR_gray f)
      (G.whiskerR₂ m f) (G.whiskerR₂ n f) where
  natTo :=
    (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp n e₁.to f))
      ((G.hom a c).vcomp (G.whiskerR₃ N.natTo f)
        (G.eqToHom₃ (G.whiskerR₂_comp e₂.to m f).symm))
  natInv :=
    (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp m e₁.inv f))
      ((G.hom a c).vcomp (G.whiskerR₃ N.natInv f)
        (G.eqToHom₃ (G.whiskerR₂_comp e₂.inv n f).symm))
  ηInv_nat := by
    have h := congrArg (fun x => (G.hom a c).vcomp (G.whiskerR₃ x f)
      ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ (G.whiskerR₂ e₂.inv f)) (G.whiskerR₂_comp e₂.to m f).symm).trans
        (G.whiskerR₂_comp e₂.inv ((G.hom b c).comp₁ e₂.to m) f).symm))) N.ηInv_nat
    simp only [G.whiskerR₃_vcomp, gray_whiskerR₃_eqToHom₂, gray_whiskerR₃_hcomp',
               G.whiskerR₃_id, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right] at h
    change (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerR₂ m f)))
      ((G.hom a c).vcomp ((G.hom a c).hcomp (e₂.whiskerR_gray f).ηInv ((G.hom a c).id₂ (G.whiskerR₂ m f)))
        ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e₂.inv f) (G.whiskerR₂ e₂.to f) (G.whiskerR₂ m f)).symm)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ m f)))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ m f)) (e₁.whiskerR_gray f).ηInv)
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ m f) (G.whiskerR₂ e₁.inv f) (G.whiskerR₂ e₁.to f)))
            ((G.hom a c).vcomp ((G.hom a c).hcomp
                ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp m e₁.inv f))
                  ((G.hom a c).vcomp (G.whiskerR₃ N.natInv f)
                    (G.eqToHom₃ (G.whiskerR₂_comp e₂.inv n f).symm)))
                ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f)))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e₂.inv f) (G.whiskerR₂ n f) (G.whiskerR₂ e₁.to f)).symm)
                ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₂.inv f))
                  ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp n e₁.to f))
                    ((G.hom a c).vcomp (G.whiskerR₃ N.natTo f)
                      (G.eqToHom₃ (G.whiskerR₂_comp e₂.to m f).symm))))))))
    simp only [S2Equiv.whiskerR_gray, GrayCore.eqToHom₃,
               s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right]
    exact h
  εInv_nat := by
    have h := congrArg (fun x => (G.hom a c).vcomp
      ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.whiskerR₂ n f)) (G.whiskerR₂_comp e₁.to e₁.inv f)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp n ((G.hom b c).comp₁ e₁.to e₁.inv) f))
        (G.whiskerR₃ x f))) N.εInv_nat
    simp only [G.whiskerR₃_vcomp, gray_whiskerR₃_eqToHom₂, gray_whiskerR₃_hcomp',
               G.whiskerR₃_id, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right] at h
    change (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ n f) (G.whiskerR₂ e₁.to f) (G.whiskerR₂ e₁.inv f)))
      ((G.hom a c).vcomp ((G.hom a c).hcomp
          ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp n e₁.to f))
            ((G.hom a c).vcomp (G.whiskerR₃ N.natTo f)
              (G.eqToHom₃ (G.whiskerR₂_comp e₂.to m f).symm)))
          ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e₂.to f) (G.whiskerR₂ m f) (G.whiskerR₂ e₁.inv f)).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₂.to f))
              ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerR₂_comp m e₁.inv f))
                ((G.hom a c).vcomp (G.whiskerR₃ N.natInv f)
                  (G.eqToHom₃ (G.whiskerR₂_comp e₂.inv n f).symm))))
            ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e₂.to f) (G.whiskerR₂ e₂.inv f) (G.whiskerR₂ n f)))
              ((G.hom a c).vcomp ((G.hom a c).hcomp (e₂.whiskerR_gray f).εInv ((G.hom a c).id₂ (G.whiskerR₂ n f)))
                ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerR₂ n f)).symm)))))) =
      (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ n f)) (e₁.whiskerR_gray f).εInv)
        ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ n f)).symm)
    simp only [S2Equiv.whiskerR_gray, GrayCore.eqToHom₃,
               s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right]
    exact h

/-- Left-whisker an `S2EquivNat` by a 1-cell `k` in a `GrayCategory`. -/
def S2EquivNat.whiskerL_id {G : GrayCategory} {a b c : G.Obj}
    (k : G.Hom₁ b c) {x₁ y₁ x₂ y₂ : G.Hom₁ a b}
    {e₁ : S2Equiv (G.hom a b) x₁ y₁} {e₂ : S2Equiv (G.hom a b) x₂ y₂}
    {m : G.Hom₂ x₁ x₂} {n : G.Hom₂ y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n) :
    S2EquivNat (e₁.whiskerL_gray k) (e₂.whiskerL_gray k)
      (G.whiskerL₂ k m) (G.whiskerL₂ k n) where
  natTo :=
    (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k n e₁.to))
      ((G.hom a c).vcomp (G.whiskerL₃ k N.natTo)
        (G.eqToHom₃ (G.whiskerL₂_comp k e₂.to m).symm))
  natInv :=
    (G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k m e₁.inv))
      ((G.hom a c).vcomp (G.whiskerL₃ k N.natInv)
        (G.eqToHom₃ (G.whiskerL₂_comp k e₂.inv n).symm))
  ηInv_nat := by
    have h := congrArg (fun x => (G.hom a c).vcomp (G.whiskerL₃ k x)
      ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ (G.whiskerL₂ k e₂.inv)) (G.whiskerL₂_comp k e₂.to m).symm).trans
        (G.whiskerL₂_comp k e₂.inv ((G.hom a b).comp₁ e₂.to m)).symm))) N.ηInv_nat
    simp only [G.whiskerL₃_vcomp, gray_whiskerL₃_eqToHom₂, gray_whiskerL₃_hcomp',
               G.whiskerL₃_id, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right] at h
    change (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ k m)))
      ((G.hom a c).vcomp ((G.hom a c).hcomp (e₂.whiskerL_gray k).ηInv ((G.hom a c).id₂ (G.whiskerL₂ k m)))
        ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k e₂.inv) (G.whiskerL₂ k e₂.to) (G.whiskerL₂ k m)).symm)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerL₂ k m)))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ k m)) (e₁.whiskerL_gray k).ηInv)
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k m) (G.whiskerL₂ k e₁.inv) (G.whiskerL₂ k e₁.to)))
            ((G.hom a c).vcomp ((G.hom a c).hcomp
                ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k m e₁.inv))
                  ((G.hom a c).vcomp (G.whiskerL₃ k N.natInv)
                    (G.eqToHom₃ (G.whiskerL₂_comp k e₂.inv n).symm)))
                ((G.hom a c).id₂ (G.whiskerL₂ k e₁.to)))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k e₂.inv) (G.whiskerL₂ k n) (G.whiskerL₂ k e₁.to)).symm)
                ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ k e₂.inv))
                  ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k n e₁.to))
                    ((G.hom a c).vcomp (G.whiskerL₃ k N.natTo)
                      (G.eqToHom₃ (G.whiskerL₂_comp k e₂.to m).symm))))))))
    simp only [S2Equiv.whiskerL_gray, GrayCore.eqToHom₃,
               s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right]
    exact h
  εInv_nat := by
    have h := congrArg (fun x => (G.hom a c).vcomp
      ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.whiskerL₂ k n)) (G.whiskerL₂_comp k e₁.to e₁.inv)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp k n ((G.hom a b).comp₁ e₁.to e₁.inv)))
        (G.whiskerL₃ k x))) N.εInv_nat
    simp only [G.whiskerL₃_vcomp, gray_whiskerL₃_eqToHom₂, gray_whiskerL₃_hcomp',
               G.whiskerL₃_id, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right] at h
    change (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k n) (G.whiskerL₂ k e₁.to) (G.whiskerL₂ k e₁.inv)))
      ((G.hom a c).vcomp ((G.hom a c).hcomp
          ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k n e₁.to))
            ((G.hom a c).vcomp (G.whiskerL₃ k N.natTo)
              (G.eqToHom₃ (G.whiskerL₂_comp k e₂.to m).symm)))
          ((G.hom a c).id₂ (G.whiskerL₂ k e₁.inv)))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k e₂.to) (G.whiskerL₂ k m) (G.whiskerL₂ k e₁.inv)).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ k e₂.to))
              ((G.hom a c).vcomp (G.eqToHom₃ (G.whiskerL₂_comp k m e₁.inv))
                ((G.hom a c).vcomp (G.whiskerL₃ k N.natInv)
                  (G.eqToHom₃ (G.whiskerL₂_comp k e₂.inv n).symm))))
            ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ k e₂.to) (G.whiskerL₂ k e₂.inv) (G.whiskerL₂ k n)))
              ((G.hom a c).vcomp ((G.hom a c).hcomp (e₂.whiskerL_gray k).εInv ((G.hom a c).id₂ (G.whiskerL₂ k n)))
                ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ k n)).symm)))))) =
      (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ k n)) (e₁.whiskerL_gray k).εInv)
        ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerL₂ k n)).symm)
    simp only [S2Equiv.whiskerL_gray, GrayCore.eqToHom₃,
               s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc,
               s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
               s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp_right]
    exact h

/-- Derived right unit degeneracy for `G.interInv`. -/
private theorem gray_interInv_id_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f))
      (G.interInv β ((G.hom a b).id₁ f)) =
    (G.hom a c).eqToHom₂ (G.interTgt_id_right β f) := by
  have h := congrArg (fun x => (G.hom a c).vcomp x (G.interInv β ((G.hom a b).id₁ f)))
    (G.inter_id_right β f)
  rw [(G.hom a c).vcomp_assoc, G.inter_comp_inv, (G.hom a c).vcomp_id] at h
  exact h.symm

/-- Derived right vertical composite law for `G.interInv`. -/
private theorem gray_interInv_comp_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.interInv β ((G.hom a b).comp₁ α₂ α₁) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
        ((G.hom a c).vcomp
          ((G.hom a c).whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
          ((G.hom a c).vcomp
            ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
            ((G.hom a c).vcomp
              ((G.hom a c).whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
              ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))) := by
  let rhs :=
    (G.hom a c).vcomp
      ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
      ((G.hom a c).vcomp
        ((G.hom a c).whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
        ((G.hom a c).vcomp
          ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
          ((G.hom a c).vcomp
            ((G.hom a c).whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
            ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm))))
  have hprod : (G.hom a c).vcomp rhs (G.inter β ((G.hom a b).comp₁ α₂ α₁)) =
      (G.hom a c).id₂ (G.interSrc β ((G.hom a b).comp₁ α₂ α₁)) := by
    dsimp only [rhs]
    rw [G.inter_comp_right]
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)
          ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' α₂)) (G.interInv β α₁))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' α₂)) (G.inter β α₁)),
        ← s2_hcomp_vcomp_right, G.inter_inv_comp, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
          ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁)),
        mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.interInv β α₂) ((G.hom a c).id₂ (G.whiskerL₂ g α₁)))
          ((G.hom a c).hcomp (G.inter β α₂) ((G.hom a c).id₂ (G.whiskerL₂ g α₁))),
        ← s2_hcomp_vcomp_left, G.inter_inv_comp, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp]
    exact mate_eqToHom₂_symm_left (G.hom a c) (G.interSrc_comp_right β α₂ α₁)
  have h := congrArg (fun x => (G.hom a c).vcomp x (G.interInv β ((G.hom a b).comp₁ α₂ α₁))) hprod
  rw [(G.hom a c).vcomp_assoc, G.inter_comp_inv, (G.hom a c).vcomp_id, (G.hom a c).id_vcomp] at h
  exact h.symm

/-- Interchanger `S2EquivNat` for right-whiskering `e` along a 2-cell `α : f₁ ⇒ f₂`. -/
def S2EquivNat.interR {G : GrayCategory} {a b c : G.Obj}
    {g h : G.Hom₁ b c} (e : S2Equiv (G.hom b c) g h)
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    S2EquivNat (e.whiskerR_gray f₁) (e.whiskerR_gray f₂)
      (G.whiskerL₂ g α) (G.whiskerL₂ h α) where
  natTo := G.inter e.to α
  natInv := G.inter e.inv α
  ηInv_nat := by
    have hnat := G.inter_natural e.ηInv ((G.hom a b).id₂ α)
    rw [G.whiskerL₃_id] at hnat
    have hid := G.inter_id_left g α
    have hid' : G.inter ((G.hom b c).id₁ g) α =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g α).symm)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_left g α)) := by
      have h := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g α).symm)) hid
      rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h
      exact h
    rw [hid', G.inter_comp_left] at hnat
    have h2 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g α))) hnat
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.whiskerL, Strict2Cat.whiskerR] at h2
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interTgt_id_left g α))
          ((G.hom a c).eqToHom₂ (G.interTgt_id_left g α).symm),
        mate_eqToHom₂_symm_right, (G.hom a c).id_vcomp] at h2
    have h3 := congrArg (fun x => (G.hom a c).vcomp x ((G.hom a c).eqToHom₂ (G.interSrc_comp_left e.inv e.to α).symm)) h2
    simp only [(G.hom a c).vcomp_assoc] at h3
    rw [mate_eqToHom₂_symm_right, (G.hom a c).vcomp_id] at h3
    dsimp only [S2Equiv.whiskerR_gray]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc]
    have hL :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ g α)))
          ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_id g f₂)) ((G.hom a c).id₂ (G.whiskerL₂ g α))) =
        (G.hom a c).eqToHom₂ (G.interSrc_id_left g α) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ g α))), hL]
    have hL2 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e.inv e.to f₂).symm) ((G.hom a c).id₂ (G.whiskerL₂ g α)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e.inv f₂) (G.whiskerR₂ e.to f₂) (G.whiskerL₂ g α)).symm) =
        (G.hom a c).eqToHom₂ (G.interSrc_comp_left e.inv e.to α).symm := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [hL2, ← h3]
    have hR1 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerL₂ g α)))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g α)) ((G.hom a c).eqToHom₂ (G.whiskerR₂_id g f₁))) =
        (G.hom a c).eqToHom₂ (G.interTgt_id_left g α) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerL₂ g α))), hR1]
    have hR2 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g α)) ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e.inv e.to f₁).symm))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ g α) (G.whiskerR₂ e.inv f₁) (G.whiskerR₂ e.to f₁))) =
        (G.hom a c).eqToHom₂ (G.interTgt_comp_left e.inv e.to α) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g α)) ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e.inv e.to f₁).symm)), hR2]
    rfl
  εInv_nat := by
    have hnat := G.inter_natural e.εInv ((G.hom a b).id₂ α)
    rw [G.whiskerL₃_id] at hnat
    have hid := G.inter_id_left h α
    have hid' : G.inter ((G.hom b c).id₁ h) α =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left h α).symm)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α)) := by
      have h := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left h α).symm)) hid
      rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h
      exact h
    rw [hid', G.inter_comp_left] at hnat
    have h2 := congrArg (fun x => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e.to e.inv α).symm)
      ((G.hom a c).vcomp x ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α).symm))) hnat
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc] at h2
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e.to e.inv α).symm)
          ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e.to e.inv α)),
        mate_eqToHom₂_symm_left (G.hom a c) (G.interTgt_comp_left e.to e.inv α), (G.hom a c).id_vcomp,
        mate_eqToHom₂_symm_right (G.hom a c) (G.interSrc_id_left h α), (G.hom a c).vcomp_id] at h2
    dsimp only [S2Equiv.whiskerR_gray]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc]
    have hL2 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e.to f₂) (G.whiskerR₂ e.inv f₂) (G.whiskerL₂ h α)))
          ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e.to e.inv f₂)) ((G.hom a c).id₂ (G.whiskerL₂ h α))) =
        (G.hom a c).eqToHom₂ (G.interSrc_comp_left e.to e.inv α) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e.to f₂) (G.whiskerR₂ e.inv f₂) (G.whiskerL₂ h α))), hL2]
    have hL3 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_id h f₂).symm) ((G.hom a c).id₂ (G.whiskerL₂ h α)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ h α)).symm) =
        (G.hom a c).eqToHom₂ (G.interSrc_id_left h α).symm := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [hL3, ← h2]
    have hL1 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ h α) (G.whiskerR₂ e.to f₁) (G.whiskerR₂ e.inv f₁)))
          ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e.to e.inv α).symm) =
        (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ h α)) ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e.to e.inv f₁)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ h α) (G.whiskerR₂ e.to f₁) (G.whiskerR₂ e.inv f₁))), hL1]
    have hR :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ h α)) ((G.hom a c).eqToHom₂ (G.whiskerR₂_id h f₁).symm))
          ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerL₂ h α)).symm) =
        (G.hom a c).eqToHom₂ (G.interTgt_id_left h α).symm := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [hR]

/-- Interchanger `S2EquivNat` for left-whiskering `e` along a 2-cell `β : g₁ ⇒ g₂`. -/
def S2EquivNat.interL {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂)
    {f h : G.Hom₁ a b} (e : S2Equiv (G.hom a b) f h) :
    S2EquivNat (e.whiskerL_gray g₁) (e.whiskerL_gray g₂)
      (G.whiskerR₂ β f) (G.whiskerR₂ β h) where
  natTo := G.interInv β e.to
  natInv := G.interInv β e.inv
  ηInv_nat := by
    have hnat := G.interInv_natural ((G.hom b c).id₂ β) e.ηInv
    rw [G.whiskerR₃_id] at hnat
    have hid := gray_interInv_id_right G β f
    have hid' : G.interInv β ((G.hom a b).id₁ f) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f).symm)
          ((G.hom a c).eqToHom₂ (G.interTgt_id_right β f)) := by
      have h := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f).symm)) hid
      rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h
      exact h
    rw [hid', gray_interInv_comp_right] at hnat
    have h2 := congrArg (fun x => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f))
      ((G.hom a c).vcomp x ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β e.inv e.to)))) hnat
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc] at h2
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f))
          ((G.hom a c).eqToHom₂ (G.interSrc_id_right β f).symm),
        mate_eqToHom₂_symm_right (G.hom a c) (G.interSrc_id_right β f), (G.hom a c).id_vcomp,
        mate_eqToHom₂_symm_left (G.hom a c) (G.interTgt_comp_right β e.inv e.to), (G.hom a c).vcomp_id] at h2
    dsimp only [S2Equiv.whiskerL_gray]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc]
    have hL1 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerR₂ β f)))
          ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g₂ f)) ((G.hom a c).id₂ (G.whiskerR₂ β f))) =
        (G.hom a c).eqToHom₂ (G.interTgt_id_right β f) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerR₂ β f))), hL1]
    have hL2 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g₂ e.inv e.to).symm) ((G.hom a c).id₂ (G.whiskerR₂ β f)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ g₂ e.inv) (G.whiskerL₂ g₂ e.to) (G.whiskerR₂ β f)).symm) =
        (G.hom a c).eqToHom₂ (G.interTgt_comp_right β e.inv e.to) := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [hL2, ← h2]
    have hR1 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ β f)))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β f)) ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g₁ f))) =
        (G.hom a c).eqToHom₂ (G.interSrc_id_right β f) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ β f))), hR1]
    have hR2 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β f)) ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g₁ e.inv e.to).symm))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ β f) (G.whiskerL₂ g₁ e.inv) (G.whiskerL₂ g₁ e.to))) =
        (G.hom a c).eqToHom₂ (G.interSrc_comp_right β e.inv e.to).symm := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β f)) ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g₁ e.inv e.to).symm)), hR2]
  εInv_nat := by
    have hnat := G.interInv_natural ((G.hom b c).id₂ β) e.εInv
    rw [G.whiskerR₃_id] at hnat
    have hid := gray_interInv_id_right G β h
    have hid' : G.interInv β ((G.hom a b).id₁ h) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β h).symm)
          ((G.hom a c).eqToHom₂ (G.interTgt_id_right β h)) := by
      have h' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β h).symm)) hid
      rw [← (G.hom a c).vcomp_assoc, mate_eqToHom₂_symm_left, (G.hom a c).id_vcomp] at h'
      exact h'
    rw [hid', gray_interInv_comp_right] at hnat
    have h2 := congrArg (fun x => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β e.to e.inv))
      ((G.hom a c).vcomp x ((G.hom a c).eqToHom₂ (G.interTgt_id_right β h).symm))) hnat
    simp only [Strict2Cat.whiskerL, Strict2Cat.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc] at h2
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β e.to e.inv))
          ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β e.to e.inv).symm),
        mate_eqToHom₂_symm_right (G.hom a c) (G.interSrc_comp_right β e.to e.inv), (G.hom a c).id_vcomp,
        mate_eqToHom₂_symm_right (G.hom a c) (G.interTgt_id_right β h), (G.hom a c).vcomp_id] at h2
    dsimp only [S2Equiv.whiskerL_gray]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a c).vcomp_assoc]
    have hL2 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ g₂ e.to) (G.whiskerL₂ g₂ e.inv) (G.whiskerR₂ β h)))
          ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g₂ e.to e.inv)) ((G.hom a c).id₂ (G.whiskerR₂ β h))) =
        (G.hom a c).eqToHom₂ (G.interTgt_comp_right β e.to e.inv).symm := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ g₂ e.to) (G.whiskerL₂ g₂ e.inv) (G.whiskerR₂ β h))), hL2]
    have hL3 :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g₂ h).symm) ((G.hom a c).id₂ (G.whiskerR₂ β h)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerR₂ β h)).symm) =
        (G.hom a c).eqToHom₂ (G.interTgt_id_right β h).symm := by
      simp only [s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp]
    rw [hL3, ← h2]
    have hL1 :
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ β h) (G.whiskerL₂ g₁ e.to) (G.whiskerL₂ g₁ e.inv)))
          ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β e.to e.inv)) =
        (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β h)) ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g₁ e.to e.inv)) := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ β h) (G.whiskerL₂ g₁ e.to) (G.whiskerL₂ g₁ e.inv))), hL1]
    have hR :
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β h)) ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g₁ h).symm))
          ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ β h)).symm) =
        (G.hom a c).eqToHom₂ (G.interSrc_id_right β h).symm := by
      simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp]
    rw [hR]

/-- Full Gray right-whiskering of `S2EquivNat` along a 2-cell `α : f₁ ⇒ f₂`. -/
def S2EquivNat.whiskerR_gray {G : GrayCategory} {a b c : G.Obj}
    {x₁ y₁ x₂ y₂ : G.Hom₁ b c}
    {e₁ : S2Equiv (G.hom b c) x₁ y₁} {e₂ : S2Equiv (G.hom b c) x₂ y₂}
    {m : G.Hom₂ x₁ x₂} {n : G.Hom₂ y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n) {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    S2EquivNat (e₁.whiskerR_gray f₁) (e₂.whiskerR_gray f₂)
      (G.interSrc m α) (G.interSrc n α) :=
  (N.whiskerR_id f₂).hcomp (S2EquivNat.interR e₁ α)

/-- Full Gray left-whiskering of `S2EquivNat` along a 2-cell `β : g₁ ⇒ g₂`. -/
def S2EquivNat.whiskerL_gray {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂)
    {x₁ y₁ x₂ y₂ : G.Hom₁ a b}
    {e₁ : S2Equiv (G.hom a b) x₁ y₁} {e₂ : S2Equiv (G.hom a b) x₂ y₂}
    {m : G.Hom₂ x₁ x₂} {n : G.Hom₂ y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n) :
    S2EquivNat (e₁.whiskerL_gray g₁) (e₂.whiskerL_gray g₂)
      (G.interSrc β m) (G.interSrc β n) :=
  (S2EquivNat.interL β e₂).hcomp (N.whiskerL_id g₁)

end Strict2CatMateCalculus

end TriDHTT
