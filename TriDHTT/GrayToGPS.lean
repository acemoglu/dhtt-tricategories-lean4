/-
  TriDHTT — Machine-Verified `GrayCategory → GPSTricategory` Instantiation
  Constructs a genuine weak Gordon–Power–Street tricategory `G.toGPSTricategory`
  from any `GrayCategory G`, instantiates `dhttGPSTricategory Ξ` on the free
  syntactic DHTT Gray-category `ℱ_DHTT(Ξ)`, and proves that its GPS horizontal
  compositor `φ²` is strictly non-trivial (Koszul sign `-1 ≠ +1` on `Ξ_dir`).
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.GPSTricategory
import TriDHTT.SuperGray

set_option autoImplicit false

namespace TriDHTT

/-! ## 1. Strict 2-Category `eqToHom₂` Calculus & Inverse Gray Interchanger Laws -/

namespace Strict2Cat

/-- Pushing `eqToHom₂` past an arbitrary 2-cell in `hcomp`:
`hcomp (eqToHom₂ p) (eqToHom₂ q)` is `eqToHom₂ (congrArg₂ comp₁ p q)`. -/
theorem hcomp_eqToHom₂_eq (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b} (p : g₁ = g₂) (q : f₁ = f₂) :
    K.hcomp (K.eqToHom₂ p) (K.eqToHom₂ q) = K.eqToHom₂ (congr (congrArg K.comp₁ p) q) :=
  K.toStrict2CatCore.hcomp_eqToHom₂ p q

theorem vcomp_eqToHom₂_eq (K : Strict2Cat) {a b : K.Obj}
    {f g h : K.Hom a b} (q : g = h) (p : f = g) :
    K.vcomp (K.eqToHom₂ q) (K.eqToHom₂ p) = K.eqToHom₂ (p.trans q) :=
  K.toStrict2CatCore.eqToHom₂_trans p q

theorem vcomp_eqToHom₂_assoc (K : Strict2Cat) {a b : K.Obj}
    {u v w z : K.Hom a b} (q : v = w) (p : u = v) (Φ : K.Hom2 z u) :
    K.vcomp (K.eqToHom₂ q) (K.vcomp (K.eqToHom₂ p) Φ) =
      K.vcomp (K.eqToHom₂ (p.trans q)) Φ := by
  rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq]

theorem eqToHom₂_split (K : Strict2Cat) {a b : K.Obj}
    {u v w : K.Hom a b} (p : u = v) (q : u = w) :
    K.eqToHom₂ q = K.vcomp (K.eqToHom₂ (p.symm.trans q)) (K.eqToHom₂ p) :=
  (K.vcomp_eqToHom₂_eq (p.symm.trans q) p).symm

theorem eqToHom₂_rfl (K : Strict2Cat) {a b : K.Obj} (f : K.Hom a b) :
    K.eqToHom₂ (rfl : f = f) = K.id₂ f := rfl

/-- Whiskering an `eqToHom₂` on the left by `id₂ g` yields `eqToHom₂`. -/
theorem hL_vcomp (K : Strict2Cat) {a b c : K.Obj} {u v w : K.Hom a b} (k : K.Hom b c)
    (Φ₂ : K.Hom2 v w) (Φ₁ : K.Hom2 u v) :
    K.hcomp (K.id₂ k) (K.vcomp Φ₂ Φ₁) =
      K.vcomp (K.hcomp (K.id₂ k) Φ₂) (K.hcomp (K.id₂ k) Φ₁) := by
  rw [K.interchange, K.id_vcomp]

theorem hR_vcomp (K : Strict2Cat) {a b c : K.Obj} {u v w : K.Hom b c} (k : K.Hom a b)
    (Φ₂ : K.Hom2 v w) (Φ₁ : K.Hom2 u v) :
    K.hcomp (K.vcomp Φ₂ Φ₁) (K.id₂ k) =
      K.vcomp (K.hcomp Φ₂ (K.id₂ k)) (K.hcomp Φ₁ (K.id₂ k)) := by
  rw [K.interchange, K.id_vcomp]

theorem whiskerL_eqToHom₂ (K : Strict2Cat) {a b c : K.Obj}
    (g : K.Hom b c) {f₁ f₂ : K.Hom a b} (p : f₁ = f₂) :
    K.hcomp (K.id₂ g) (K.eqToHom₂ p) = K.eqToHom₂ (congrArg (K.comp₁ g) p) := by
  cases p; exact K.hcomp_id g f₁

/-- Whiskering an `eqToHom₂` on the right by `id₂ f` yields `eqToHom₂`. -/
theorem whiskerR_eqToHom₂ (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} (p : g₁ = g₂) (f : K.Hom a b) :
    K.hcomp (K.eqToHom₂ p) (K.id₂ f) = K.eqToHom₂ (congrArg (fun x => K.comp₁ x f) p) := by
  cases p; exact K.hcomp_id g₁ f

/-- Conjugation by `eqToHom₂` is functorial: if `α = β` and `Φ : α₁ ⇛ α₂`,
then `eqToHom₂` moves across `vcomp` and `hcomp` cleanly. -/
theorem vcomp_eqToHom₂_cancel_left (K : Strict2Cat) {a b : K.Obj}
    {f g : K.Hom a b} (p : f = g) :
    K.vcomp (K.eqToHom₂ p.symm) (K.eqToHom₂ p) = K.id₂ f :=
  K.toStrict2CatCore.eqToHom₂_trans p p.symm

theorem vcomp_eqToHom₂_cancel_right (K : Strict2Cat) {a b : K.Obj}
    {f g : K.Hom a b} (p : f = g) :
    K.vcomp (K.eqToHom₂ p) (K.eqToHom₂ p.symm) = K.id₂ g :=
  K.toStrict2CatCore.eqToHom₂_trans p.symm p

/-- Naturality of `eqToHom₂` in `hcomp`: `eqToHom₂` commutes with `hcomp` on the other factor. -/
theorem hcomp_eqToHom₂_left_comm (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} (p : g₁ = g₂) {f₁ f₂ : K.Hom a b} (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (K.eqToHom₂ (congrArg (fun x => K.comp₁ x f₂) p)) (K.hcomp (K.id₂ g₁) Φ) =
      K.vcomp (K.hcomp (K.id₂ g₂) Φ) (K.eqToHom₂ (congrArg (fun x => K.comp₁ x f₁) p)) := by
  cases p
  rw [eqToHom₂_rfl, eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]

theorem hcomp_eqToHom₂_right_comm (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} (Ψ : K.Hom2 g₁ g₂) {f₁ f₂ : K.Hom a b} (q : f₁ = f₂) :
    K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ g₂) q)) (K.hcomp Ψ (K.id₂ f₁)) =
      K.vcomp (K.hcomp Ψ (K.id₂ f₂)) (K.eqToHom₂ (congrArg (K.comp₁ g₁) q)) := by
  cases q
  rw [eqToHom₂_rfl, eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]

/-- General `hcomp` with an `eqToHom₂` on the left factors via `whiskerR_eqToHom₂`. -/
theorem hcomp_eqToHom₂_left (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} (p : g₁ = g₂) {f₁ f₂ : K.Hom a b} (Φ : K.Hom2 f₁ f₂) :
    K.hcomp (K.eqToHom₂ p) Φ =
      K.vcomp (K.eqToHom₂ (congrArg (fun x => K.comp₁ x f₂) p)) (K.hcomp (K.id₂ g₁) Φ) := by
  cases p
  rw [eqToHom₂_rfl, eqToHom₂_rfl, K.id_vcomp]

theorem hcomp_eqToHom₂_right (K : Strict2Cat) {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} (Ψ : K.Hom2 g₁ g₂) {f₁ f₂ : K.Hom a b} (q : f₁ = f₂) :
    K.hcomp Ψ (K.eqToHom₂ q) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ g₂) q)) (K.hcomp Ψ (K.id₂ f₁)) := by
  cases q
  rw [eqToHom₂_rfl, eqToHom₂_rfl, K.id_vcomp]

/-- Associativity of `hcomp` in `K`, in convenient `eqToHom₂` form. -/
theorem hcomp_assoc_eq (K : Strict2Cat) {a b c d : K.Obj}
    {h₁ h₂ : K.Hom c d} {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b}
    (Θ : K.Hom2 h₁ h₂) (Ψ : K.Hom2 g₁ g₂) (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.assoc₁ h₂ g₂ f₂)) (K.hcomp (K.hcomp Θ Ψ) Φ) =
      K.vcomp (K.hcomp Θ (K.hcomp Ψ Φ)) (K.eqToHom₂ (K.assoc₁ h₁ g₁ f₁)) :=
  K.hcomp_assoc Θ Ψ Φ

theorem hcomp_assoc_inv_eq (K : Strict2Cat) {a b c d : K.Obj}
    {h₁ h₂ : K.Hom c d} {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b}
    (Θ : K.Hom2 h₁ h₂) (Ψ : K.Hom2 g₁ g₂) (Φ : K.Hom2 f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.assoc₁ h₂ g₂ f₂).symm) (K.hcomp Θ (K.hcomp Ψ Φ)) =
      K.vcomp (K.hcomp (K.hcomp Θ Ψ) Φ) (K.eqToHom₂ (K.assoc₁ h₁ g₁ f₁).symm) := by
  have h := K.hcomp_assoc Θ Ψ Φ
  have h1 := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ h₂ g₂ f₂).symm)) h
  rw [← K.vcomp_assoc, vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
  have h2 := congrArg (fun z => K.vcomp z (K.eqToHom₂ (K.assoc₁ h₁ g₁ f₁).symm)) h1
  rw [K.vcomp_assoc, K.vcomp_assoc, vcomp_eqToHom₂_cancel_right, K.vcomp_id] at h2
  exact h2.symm

end Strict2Cat

namespace GrayCategory

/-- `whiskerL₃` preserves `eqToHom₂`. -/
theorem whiskerL₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} {α β : G.Hom₂ f f'} (p : α = β) :
    G.whiskerL₃ g ((G.hom a b).eqToHom₂ p) =
      (G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ g) p) := by
  cases p; exact G.whiskerL₃_id g α

/-- `whiskerR₃` preserves `eqToHom₂`. -/
theorem whiskerR₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g g'} (p : β₁ = β₂) (f : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).eqToHom₂ p) f =
      (G.hom a c).eqToHom₂ (congrArg (fun x => G.whiskerR₂ x f) p) := by
  cases p; exact G.whiskerR₃_id β₁ f

/-- **Inverse G3:** `interInv (id₂ g) α` is `eqToHom₂`. -/
theorem interInv_id_left (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    G.interInv ((G.hom b c).id₁ g) α =
      (G.hom a c).eqToHom₂ ((G.interTgt_id_left g α).trans (G.interSrc_id_left g α).symm) := by
  let K := G.hom a c
  have h := G.inter_id_left g α
  have h1 := congrArg (fun z => K.vcomp (K.eqToHom₂ (G.interSrc_id_left g α).symm)
    (K.vcomp z (G.interInv ((G.hom b c).id₁ g) α))) h
  rw [K.vcomp_assoc, G.inter_comp_inv, K.vcomp_id] at h1
  rw [← K.vcomp_assoc (K.eqToHom₂ (G.interSrc_id_left g α).symm),
      K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
  rw [K.vcomp_eqToHom₂_eq] at h1
  exact h1.symm

/-- **Inverse G4:** `interInv β (id₂ f)` is `eqToHom₂`. -/
theorem interInv_id_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    G.interInv β ((G.hom a b).id₁ f) =
      (G.hom a c).eqToHom₂ ((G.interTgt_id_right β f).trans (G.interSrc_id_right β f).symm) := by
  let K := G.hom a c
  have h := G.inter_id_right β f
  have h1 := congrArg (fun z => K.vcomp (K.eqToHom₂ (G.interSrc_id_right β f).symm)
    (K.vcomp z (G.interInv β ((G.hom a b).id₁ f)))) h
  rw [K.vcomp_assoc, G.inter_comp_inv, K.vcomp_id] at h1
  rw [← K.vcomp_assoc (K.eqToHom₂ (G.interSrc_id_right β f).symm),
      K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
  rw [K.vcomp_eqToHom₂_eq] at h1
  exact h1.symm

/-- **Inverse G5:** `interInv (β₂ •₂ β₁) α` decomposes into `(β₂ ▷ f' ⋆ interInv β₁ α) • (interInv β₂ α ⋆ β₁ ▷ f)`. -/
theorem interInv_comp_left (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f') :
    G.interInv ((G.hom b c).comp₁ β₂ β₁) α =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_left β₂ β₁ α).symm)
        ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interMid_comp_left β₂ β₁ α).symm)
            ((G.hom a c).vcomp ((G.hom a c).whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f))
              ((G.hom a c).eqToHom₂ (G.interTgt_comp_left β₂ β₁ α).symm)))) := by
  let K := G.hom a c
  let rhs :=
    K.vcomp (K.eqToHom₂ (G.interSrc_comp_left β₂ β₁ α).symm)
      (K.vcomp (K.whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α))
        (K.vcomp (K.eqToHom₂ (G.interMid_comp_left β₂ β₁ α).symm)
          (K.vcomp (K.whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f))
            (K.eqToHom₂ (G.interTgt_comp_left β₂ β₁ α).symm))))
  -- Show `K.vcomp rhs (G.inter ((G.hom b c).comp₁ β₂ β₁) α) = K.id₂ _` using `G.inter_comp_left`
  have hprod : K.vcomp rhs (G.inter ((G.hom b c).comp₁ β₂ β₁) α) =
      K.id₂ (G.interSrc ((G.hom b c).comp₁ β₂ β₁) α) := by
    rw [G.inter_comp_left β₂ β₁ α]
    dsimp only [rhs]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ (G.interTgt_comp_left β₂ β₁ α).symm),
        K.vcomp_eqToHom₂_cancel_left, K.id_vcomp]
    rw [← K.vcomp_assoc (K.whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f)),
        show K.vcomp (K.whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f))
              (K.whiskerR (G.inter β₂ α) (G.whiskerR₂ β₁ f)) = K.id₂ _ by
          change K.vcomp (K.hcomp (G.interInv β₂ α) (K.id₂ (G.whiskerR₂ β₁ f)))
                         (K.hcomp (G.inter β₂ α) (K.id₂ (G.whiskerR₂ β₁ f))) = _
          rw [K.interchange, G.inter_inv_comp, K.id_vcomp, K.hcomp_id],
        K.id_vcomp]
    rw [← K.vcomp_assoc (K.eqToHom₂ (G.interMid_comp_left β₂ β₁ α).symm),
        K.vcomp_eqToHom₂_cancel_left, K.id_vcomp]
    rw [← K.vcomp_assoc (K.whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α)),
        show K.vcomp (K.whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α))
              (K.whiskerL (G.whiskerR₂ β₂ f') (G.inter β₁ α)) = K.id₂ _ by
          change K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ β₂ f')) (G.interInv β₁ α))
                         (K.hcomp (K.id₂ (G.whiskerR₂ β₂ f')) (G.inter β₁ α)) = _
          rw [K.interchange, K.id_vcomp, G.inter_inv_comp, K.hcomp_id],
        K.id_vcomp]
    exact K.vcomp_eqToHom₂_cancel_left _
  have hfin := congrArg (fun z => K.vcomp z (G.interInv ((G.hom b c).comp₁ β₂ β₁) α)) hprod
  rw [K.vcomp_assoc, G.inter_comp_inv, K.vcomp_id, K.id_vcomp] at hfin
  exact hfin.symm

/-- **Inverse G6:** `interInv β (α₂ •₂ α₁)` decomposes into `(interInv β α₂ ⋆ g ◁ α₁) • (g' ◁ α₂ ⋆ interInv β α₁)`. -/
theorem interInv_comp_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.interInv β ((G.hom a b).comp₁ α₂ α₁) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
        ((G.hom a c).vcomp ((G.hom a c).whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
            ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
              ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))) := by
  let K := G.hom a c
  let rhs :=
    K.vcomp (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
      (K.vcomp (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
        (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
          (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
            (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm))))
  have hprod : K.vcomp rhs (G.inter β ((G.hom a b).comp₁ α₂ α₁)) =
      K.id₂ (G.interSrc β ((G.hom a b).comp₁ α₂ α₁)) := by
    rw [G.inter_comp_right β α₂ α₁]
    dsimp only [rhs]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm),
        K.vcomp_eqToHom₂_cancel_left, K.id_vcomp]
    rw [← K.vcomp_assoc (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁)),
        show K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
              (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁)) = K.id₂ _ by
          change K.vcomp (K.hcomp (K.id₂ (G.whiskerL₂ g' α₂)) (G.interInv β α₁))
                         (K.hcomp (K.id₂ (G.whiskerL₂ g' α₂)) (G.inter β α₁)) = _
          rw [K.interchange, K.id_vcomp, G.inter_inv_comp, K.hcomp_id],
        K.id_vcomp]
    rw [← K.vcomp_assoc (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm),
        K.vcomp_eqToHom₂_cancel_left, K.id_vcomp]
    rw [← K.vcomp_assoc (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁)),
        show K.vcomp (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
              (K.whiskerR (G.inter β α₂) (G.whiskerL₂ g α₁)) = K.id₂ _ by
          change K.vcomp (K.hcomp (G.interInv β α₂) (K.id₂ (G.whiskerL₂ g α₁)))
                         (K.hcomp (G.inter β α₂) (K.id₂ (G.whiskerL₂ g α₁))) = _
          rw [K.interchange, G.inter_inv_comp, K.id_vcomp, K.hcomp_id],
        K.id_vcomp]
    exact K.vcomp_eqToHom₂_cancel_left _
  have hfin := congrArg (fun z => K.vcomp z (G.interInv β ((G.hom a b).comp₁ α₂ α₁))) hprod
  rw [K.vcomp_assoc, G.inter_comp_inv, K.vcomp_id, K.id_vcomp] at hfin
  exact hfin.symm

/-! ## 2. Horizontal Composition Pseudofunctor `compPseudofunctor` & Unit Pseudofunctor -/

/-- Boundary equality reassociating the source of `compPseudofunctor.mapCompHom`
to expose `G.interTgt β₁ α₂` in the middle. -/
theorem compMap_src_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    (G.hom a c).comp₁ (G.interSrc β₂ α₂) (G.interSrc β₁ α₁) =
      (G.hom a c).comp₁ (G.whiskerR₂ β₂ f₃)
        ((G.hom a c).comp₁ (G.interTgt β₁ α₂) (G.whiskerL₂ g₁ α₁)) := by
  let K := G.hom a c
  unfold GrayCore.interSrc GrayCore.interTgt
  rw [K.assoc₁, ← K.assoc₁ (G.whiskerL₂ g₂ α₂)]

/-- Boundary equality reassociating the target of `compPseudofunctor.mapCompHom`
from `G.interSrc β₁ α₂` in the middle to `G.interSrc (β₂ •₂ β₁) (α₂ •₂ α₁)`. -/
theorem compMap_tgt_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    (G.hom a c).comp₁ (G.whiskerR₂ β₂ f₃)
        ((G.hom a c).comp₁ (G.interSrc β₁ α₂) (G.whiskerL₂ g₁ α₁)) =
      G.interSrc ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁) := by
  let K := G.hom a c
  unfold GrayCore.interSrc
  rw [G.whiskerR₂_comp, G.whiskerL₂_comp, K.assoc₁, K.assoc₁]

/-- The **genuinely non-trivial** GPS compositor 3-cell
`φ²_{(β₂,α₂),(β₁,α₁)} : (β₂ ⊗ α₂) •₂ (β₁ ⊗ α₁) ⇛ (β₂ •₂ β₁) ⊗ (α₂ •₂ α₁)`
built from the inverse Gray interchanger `Σ⁻¹_{β₁, α₂}`. -/
def compMapCompHom (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.Hom₃ ((G.hom a c).comp₁ (G.interSrc β₂ α₂) (G.interSrc β₁ α₁))
           (G.interSrc ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁)) :=
  (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.compMap_tgt_eq β₂ β₁ α₂ α₁))
    ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β₂ f₃))
               ((G.hom a c).hcomp (G.interInv β₁ α₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α₁))))
      ((G.hom a c).eqToHom₂ (G.compMap_src_eq β₂ β₁ α₂ α₁)))

/-- Inverse GPS compositor `φ²⁻¹` built from the Gray interchanger `Σ_{β₁, α₂}`. -/
def compMapCompInv (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.Hom₃ (G.interSrc ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁))
           ((G.hom a c).comp₁ (G.interSrc β₂ α₂) (G.interSrc β₁ α₁)) :=
  (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.compMap_src_eq β₂ β₁ α₂ α₁).symm)
    ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β₂ f₃))
               ((G.hom a c).hcomp (G.inter β₁ α₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α₁))))
      ((G.hom a c).eqToHom₂ (G.compMap_tgt_eq β₂ β₁ α₂ α₁).symm))

theorem compMap_id_eq (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a c).id₁ (G.comp₁ g f) = G.interSrc ((G.hom b c).id₁ g) ((G.hom a b).id₁ f) := by
  unfold GrayCore.interSrc
  rw [G.whiskerR₂_id, G.whiskerL₂_id, (G.hom a c).id_comp₁]

/-- **Horizontal Composition Pseudofunctor** `⊗ : Hom(b,c) × Hom(a,b) → Hom(a,c)`
associated to any `GrayCategory G`, with non-trivial compositor `compMapCompHom`. -/
abbrev compPseudofunctor (G : GrayCategory) (a b c : G.Obj) :
    Pseudofunctor ((Bicategory.ofStrict2Cat (G.hom b c)).prod (Bicategory.ofStrict2Cat (G.hom a b)))
                  (Bicategory.ofStrict2Cat (G.hom a c)) where
  mapObj p := G.comp₁ p.1 p.2
  mapHom p := G.interSrc p.1 p.2
  mapHom2 p := (G.hom a c).hcomp (G.whiskerR₃ p.1 _) (G.whiskerL₃ _ p.2)
  map_id₂ p := by
    change (G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).id₂ p.1) _) (G.whiskerL₃ _ ((G.hom a b).id₂ p.2)) =
           (G.hom a c).id₂ (G.interSrc p.1 p.2)
    rw [G.whiskerR₃_id, G.whiskerL₃_id, (G.hom a c).hcomp_id]
  map_vcomp q p := by
    change (G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).vcomp q.1 p.1) _)
                             (G.whiskerL₃ _ ((G.hom a b).vcomp q.2 p.2)) =
           (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ q.1 _) (G.whiskerL₃ _ q.2))
                             ((G.hom a c).hcomp (G.whiskerR₃ p.1 _) (G.whiskerL₃ _ p.2))
    rw [G.whiskerR₃_vcomp, G.whiskerL₃_vcomp, (G.hom a c).interchange]
  mapCompHom p₂ p₁ := G.compMapCompHom p₂.1 p₁.1 p₂.2 p₁.2
  mapCompInv p₂ p₁ := G.compMapCompInv p₂.1 p₁.1 p₂.2 p₁.2
  mapComp_inv_hom p₂ p₁ := by
    change (G.hom a c).vcomp (G.compMapCompInv p₂.1 p₁.1 p₂.2 p₁.2) (G.compMapCompHom p₂.1 p₁.1 p₂.2 p₁.2) = _
    unfold compMapCompInv compMapCompHom
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.compMap_tgt_eq p₂.1 p₁.1 p₂.2 p₁.2).symm),
        (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ p₂.1 _)) _),
        (G.hom a c).interchange, (G.hom a c).id_vcomp, (G.hom a c).interchange, G.inter_comp_inv,
        (G.hom a c).id_vcomp, (G.hom a c).hcomp_id, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp]
    exact (G.hom a c).vcomp_eqToHom₂_cancel_left _
  mapComp_hom_inv p₂ p₁ := by
    change (G.hom a c).vcomp (G.compMapCompHom p₂.1 p₁.1 p₂.2 p₁.2) (G.compMapCompInv p₂.1 p₁.1 p₂.2 p₁.2) = _
    unfold compMapCompHom compMapCompInv
    simp only [(G.hom a c).vcomp_assoc]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.compMap_src_eq p₂.1 p₁.1 p₂.2 p₁.2)),
        (G.hom a c).vcomp_eqToHom₂_cancel_right, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ p₂.1 _)) _),
        (G.hom a c).interchange, (G.hom a c).id_vcomp, (G.hom a c).interchange, G.inter_inv_comp,
        (G.hom a c).id_vcomp, (G.hom a c).hcomp_id, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp]
    exact (G.hom a c).vcomp_eqToHom₂_cancel_right _
  mapComp_natural := by
    intro p₁ p₂ p₃ q₁ q₂ r₁ r₂ Ψ Φ
    change (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).hcomp Ψ.1 Φ.1) _)
                            (G.whiskerL₃ _ ((G.hom a b).hcomp Ψ.2 Φ.2)))
                   (G.compMapCompHom q₁.1 r₁.1 q₁.2 r₁.2) =
           (G.hom a c).vcomp (G.compMapCompHom q₂.1 r₂.1 q₂.2 r₂.2)
                   ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ.1 _) (G.whiskerL₃ _ Ψ.2))
                            ((G.hom a c).hcomp (G.whiskerR₃ Φ.1 _) (G.whiskerL₃ _ Φ.2)))
    unfold compMapCompHom
    let K := G.hom a c
    change K.vcomp _ (K.vcomp (K.eqToHom₂ _) (K.vcomp (K.hcomp (K.id₂ _) (K.hcomp _ (K.id₂ _))) (K.eqToHom₂ _))) =
           K.vcomp (K.vcomp (K.eqToHom₂ _) (K.vcomp (K.hcomp (K.id₂ _) (K.hcomp _ (K.id₂ _))) (K.eqToHom₂ _))) _
    -- Rewrite `whiskerR₃ (hcomp Ψ.1 Φ.1)` via `G.whiskerR₃_hcomp` and `whiskerL₃ (hcomp Ψ.2 Φ.2)` via `G.whiskerL₃_hcomp`:
    have hR := G.whiskerR₃_hcomp Ψ.1 Φ.1 p₃.2
    have hL := G.whiskerL₃_hcomp p₁.1 Ψ.2 Φ.2
    -- Isolate `G.whiskerR₃ (hcomp Ψ.1 Φ.1)` by moving `eqToHom₂` to the right:
    have hR' : G.whiskerR₃ ((G.hom b c).hcomp Ψ.1 Φ.1) p₃.2 =
        K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp q₂.1 r₂.1 p₃.2).symm)
          (K.vcomp (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerR₃ Φ.1 p₃.2))
                   (K.eqToHom₂ (G.whiskerR₂_comp q₁.1 r₁.1 p₃.2))) := by
      have h1 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp q₂.1 r₂.1 p₃.2).symm)) hR
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
      exact h1
    have hL' : G.whiskerL₃ p₁.1 ((G.hom a b).hcomp Ψ.2 Φ.2) =
        K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp p₁.1 q₂.2 r₂.2).symm)
          (K.vcomp (K.hcomp (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2))
                   (K.eqToHom₂ (G.whiskerL₂_comp p₁.1 q₁.2 r₁.2))) := by
      have h1 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp p₁.1 q₂.2 r₂.2).symm)) hL
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
      exact h1
    rw [hR', hL']
    -- Factor `hcomp (vcomp ... ) (vcomp ... )` via `K.interchange`:
    rw [← K.interchange, ← K.interchange]
    -- Collapse `hcomp eqToHom₂ eqToHom₂` into `eqToHom₂`:
    rw [K.hcomp_eqToHom₂_eq, K.hcomp_eqToHom₂_eq]
    simp only [K.vcomp_assoc]
    -- Merge `eqToHom₂` with `compMap_tgt_eq` on LHS, then move `hcomp`s past `assoc₁`!
    rw [← K.vcomp_assoc (K.eqToHom₂ (congr (congrArg K.comp₁ (G.whiskerR₂_comp q₁.1 r₁.1 p₃.2))
                                           (G.whiskerL₂_comp p₁.1 q₁.2 r₁.2)))
                        (K.eqToHom₂ (G.compMap_tgt_eq _ _ _ _)),
        K.vcomp_eqToHom₂_eq]
    -- Reassociate `((ΨR ⋆ ΦR) ⋆ (ΨL ⋆ ΦL))` to `ΨR ⋆ ((ΦR ⋆ ΨL) ⋆ ΦL)` via `K.hcomp_assoc_eq`:
    have hassoc :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ q₂.1 p₃.2) (K.comp₁ (G.interSrc r₂.1 q₂.2) (G.whiskerL₂ p₁.1 r₂.2)) =
                 K.comp₁ (K.comp₁ (G.whiskerR₂ q₂.1 p₃.2) (G.whiskerR₂ r₂.1 p₃.2))
                         (K.comp₁ (G.whiskerL₂ p₁.1 q₂.2) (G.whiskerL₂ p₁.1 r₂.2))
          unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁]))
          (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2)
            (K.hcomp (K.hcomp (G.whiskerR₃ Φ.1 p₃.2) (G.whiskerL₃ p₁.1 Ψ.2)) (G.whiskerL₃ p₁.1 Φ.2))) =
        K.vcomp
          (K.hcomp (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerR₃ Φ.1 p₃.2))
                   (K.hcomp (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2)))
          (K.eqToHom₂ (by
            change K.comp₁ (G.whiskerR₂ q₁.1 p₃.2) (K.comp₁ (G.interSrc r₁.1 q₁.2) (G.whiskerL₂ p₁.1 r₁.2)) =
                   K.comp₁ (K.comp₁ (G.whiskerR₂ q₁.1 p₃.2) (G.whiskerR₂ r₁.1 p₃.2))
                           (K.comp₁ (G.whiskerL₂ p₁.1 q₁.2) (G.whiskerL₂ p₁.1 r₁.2))
            unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁])) := by
      have h1 := K.hcomp_assoc_inv_eq (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerR₃ Φ.1 p₃.2)
                   (K.hcomp (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2))
      have h2 := K.hcomp_assoc_inv_eq (G.whiskerR₃ Φ.1 p₃.2) (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2)
      -- Combine h1 and `id ⋆ h2`:
      have h2L := congrArg (K.hcomp (K.id₂ (G.whiskerR₂ q₂.1 p₃.2))) h2
      -- Even simpler: rewrite `(ΨR ⋆ ΦR) ⋆ (ΨL ⋆ ΦL)` via `h1` and `h2`!
      have hA := K.hcomp_assoc_eq (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerR₃ Φ.1 p₃.2)
                   (K.hcomp (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2))
      have hB := K.hcomp_assoc_eq (G.whiskerR₃ Φ.1 p₃.2) (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2)
      -- Multiply hA on the left by `id ⋆ eqToHom₂ (assoc₁ ...).symm`? No, just use `hA` and `hB` directly:
      -- hA : eq(assoc) ∘ ((ΨR ⋆ ΦR) ⋆ (ΨL ⋆ ΦL)) = (ΨR ⋆ (ΦR ⋆ (ΨL ⋆ ΦL))) ∘ eq(assoc)
      -- hB : eq(assoc) ∘ ((ΦR ⋆ ΨL) ⋆ ΦL) = (ΦR ⋆ (ΨL ⋆ ΦL)) ∘ eq(assoc)
      have hB' : K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ q₂.1 p₃.2)) (K.eqToHom₂ (K.assoc₁ _ _ _)))
          (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (K.hcomp (K.hcomp (G.whiskerR₃ Φ.1 p₃.2) (G.whiskerL₃ p₁.1 Ψ.2)) (G.whiskerL₃ p₁.1 Φ.2))) =
        K.vcomp (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (K.hcomp (G.whiskerR₃ Φ.1 p₃.2) (K.hcomp (G.whiskerL₃ p₁.1 Ψ.2) (G.whiskerL₃ p₁.1 Φ.2))))
          (K.hcomp (K.id₂ (G.whiskerR₂ q₁.1 p₃.2)) (K.eqToHom₂ (K.assoc₁ _ _ _))) := by
        rw [K.interchange, K.id_vcomp, hB, K.interchange, K.vcomp_id]
      rw [K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hB'
      have hC := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ _ _ _).symm)) hB'
      rw [← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ _ _ _).symm) (K.hcomp _ _),
          h1, K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at hC
      exact hC
    -- Substitute `hassoc` on LHS!
    rw [← K.vcomp_assoc (K.hcomp (K.hcomp _ _) _), ← hassoc]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.eqToHom₂ _), K.vcomp_eqToHom₂_eq]
    rw [← K.vcomp_assoc (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) _),
        K.interchange, K.vcomp_id, K.interchange, K.vcomp_id,
        G.interInv_natural Φ.1 Ψ.2]
    have hsplit :
        K.hcomp (G.whiskerR₃ Ψ.1 p₃.2)
          (K.hcomp (K.vcomp (G.interInv r₂.1 q₂.2) (K.hcomp (G.whiskerL₃ p₂.1 Ψ.2) (G.whiskerR₃ Φ.1 p₂.2)))
                   (G.whiskerL₃ p₁.1 Φ.2)) =
        K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ q₂.1 p₃.2)) (K.hcomp (G.interInv r₂.1 q₂.2) (K.id₂ (G.whiskerL₂ p₁.1 r₂.2))))
          (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2)
            (K.hcomp (K.hcomp (G.whiskerL₃ p₂.1 Ψ.2) (G.whiskerR₃ Φ.1 p₂.2)) (G.whiskerL₃ p₁.1 Φ.2))) := by
      rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp]
    rw [hsplit]
    have hassocR :
        K.vcomp (K.eqToHom₂ (G.compMap_src_eq q₂.1 r₂.1 q₂.2 r₂.2))
          (K.hcomp (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerL₃ p₂.1 Ψ.2))
                   (K.hcomp (G.whiskerR₃ Φ.1 p₂.2) (G.whiskerL₃ p₁.1 Φ.2))) =
        K.vcomp
          (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2)
            (K.hcomp (K.hcomp (G.whiskerL₃ p₂.1 Ψ.2) (G.whiskerR₃ Φ.1 p₂.2)) (G.whiskerL₃ p₁.1 Φ.2)))
          (K.eqToHom₂ (G.compMap_src_eq q₁.1 r₁.1 q₁.2 r₁.2)) := by
      have hA := K.hcomp_assoc_eq (G.whiskerR₃ Ψ.1 p₃.2) (G.whiskerL₃ p₂.1 Ψ.2)
                   (K.hcomp (G.whiskerR₃ Φ.1 p₂.2) (G.whiskerL₃ p₁.1 Φ.2))
      have hB := K.hcomp_assoc_inv_eq (G.whiskerL₃ p₂.1 Ψ.2) (G.whiskerR₃ Φ.1 p₂.2) (G.whiskerL₃ p₁.1 Φ.2)
      have hB' : K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ q₂.1 p₃.2)) (K.eqToHom₂ (K.assoc₁ _ _ _).symm))
          (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (K.hcomp (G.whiskerL₃ p₂.1 Ψ.2) (K.hcomp (G.whiskerR₃ Φ.1 p₂.2) (G.whiskerL₃ p₁.1 Φ.2)))) =
        K.vcomp (K.hcomp (G.whiskerR₃ Ψ.1 p₃.2) (K.hcomp (K.hcomp (G.whiskerL₃ p₂.1 Ψ.2) (G.whiskerR₃ Φ.1 p₂.2)) (G.whiskerL₃ p₁.1 Φ.2)))
          (K.hcomp (K.id₂ (G.whiskerR₂ q₁.1 p₃.2)) (K.eqToHom₂ (K.assoc₁ _ _ _).symm)) := by
        rw [K.interchange, K.id_vcomp, hB, K.interchange, K.vcomp_id]
      rw [K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hB'
      have hC := congrArg (fun z => K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ (G.whiskerR₂ q₂.1 p₃.2)) (K.assoc₁ _ _ _).symm)) z) hA
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at hC
      rw [← K.vcomp_assoc (K.eqToHom₂ _), hB', K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at hC
      exact hC
    rw [hassocR]
    simp only [K.vcomp_assoc]
  mapIdHom p := (G.hom a c).eqToHom₂ (G.compMap_id_eq p.1 p.2)
  mapIdInv p := (G.hom a c).eqToHom₂ (G.compMap_id_eq p.1 p.2).symm
  mapId_inv_hom p := (G.hom a c).vcomp_eqToHom₂_cancel_left _
  mapId_hom_inv p := (G.hom a c).vcomp_eqToHom₂_cancel_right _
  map_assoc := by
    -- Pseudofunctor Hexagon for `(β₃, α₃), (β₂, α₂), (β₁, α₁)`!
    -- Uses `G.interInv_comp_left` (G5), `G.interInv_comp_right` (G6), and `K.interchange`!
    intro p₁ p₂ p₃ p₄ r₃ r₂ r₁
    rcases r₃ with ⟨β₃, α₃⟩; rcases r₂ with ⟨β₂, α₂⟩; rcases r₁ with ⟨β₁, α₁⟩
    change (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).eqToHom₂ ((G.hom b c).assoc₁ β₃ β₂ β₁)) p₄.2)
                            (G.whiskerL₃ p₁.1 ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ α₃ α₂ α₁))))
             ((G.hom a c).vcomp (G.compMapCompHom ((G.hom b c).comp₁ β₃ β₂) β₁ ((G.hom a b).comp₁ α₃ α₂) α₁)
               ((G.hom a c).hcomp (G.compMapCompHom β₃ β₂ α₃ α₂) ((G.hom a c).id₂ (G.interSrc β₁ α₁)))) =
           (G.hom a c).vcomp (G.compMapCompHom β₃ ((G.hom b c).comp₁ β₂ β₁) α₃ ((G.hom a b).comp₁ α₂ α₁))
             ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interSrc β₃ α₃)) (G.compMapCompHom β₂ β₁ α₂ α₁))
               ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.interSrc β₃ α₃) (G.interSrc β₂ α₂) (G.interSrc β₁ α₁))))
    rw [G.whiskerR₃_eqToHom₂, G.whiskerL₃_eqToHom₂, (G.hom a c).hcomp_eqToHom₂_eq]
    unfold compMapCompHom
    rw [G.interInv_comp_right β₁ α₃ α₂, G.interInv_comp_left β₂ β₁ α₃]
    simp only [Strict2Cat.hL_vcomp, Strict2Cat.hR_vcomp,
               Strict2Cat.whiskerL_eqToHom₂, Strict2Cat.whiskerR_eqToHom₂,
               (G.hom a c).vcomp_assoc]
    let K := G.hom a c
    -- Normalize both sides into the canonical 6-factor right-associated chain:
    let b3 := G.whiskerR₂ β₃ p₄.2
    let b2_4 := G.whiskerR₂ β₂ p₄.2
    let b2_3 := G.whiskerR₂ β₂ p₃.2
    let b1_4 := G.whiskerR₂ β₁ p₄.2
    let b1_3 := G.whiskerR₂ β₁ p₃.2
    let b1_2 := G.whiskerR₂ β₁ p₂.2
    let a3_3 := G.whiskerL₂ p₃.1 α₃
    let a3_2 := G.whiskerL₂ p₂.1 α₃
    let a3_1 := G.whiskerL₂ p₁.1 α₃
    let a2_2 := G.whiskerL₂ p₂.1 α₂
    let a2_1 := G.whiskerL₂ p₁.1 α₂
    let a1_1 := G.whiskerL₂ p₁.1 α₁
    -- Factor 1 (top, `interInv β₁ α₃` in the middle of 6 factors):
    let M_top := K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ b2_4) (K.hcomp (G.interInv β₁ α₃) (K.hcomp (K.id₂ a2_1) (K.id₂ a1_1))))
    -- Factor 2 (`interInv β₂ α₃` on slots 2-3):
    let M_23 := K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.hcomp (K.id₂ b1_3) (K.hcomp (K.id₂ a2_1) (K.id₂ a1_1))))
    -- Factor 3 (`interInv β₁ α₂` on slots 4-5):
    let M_45 := K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ a3_3) (K.hcomp (K.id₂ b2_3) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1))))
    -- Factor 2' (`interInv β₂ α₃` on slots 2-3, before `interInv β₁ α₂`):
    let M_23' := K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.hcomp (K.id₂ a2_2) (K.hcomp (K.id₂ b1_2) (K.id₂ a1_1))))
    -- Factor 3' (`interInv β₁ α₂` on slots 4-5, after `interInv β₂ α₃`):
    let M_45' := K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ b2_4) (K.hcomp (K.id₂ a3_2) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1))))
    -- Commutation of the middle interchangers follows from `K.interchange`;
    -- first normalize `eqToHom₂` factors across `hcomp`:
    have hnormL1 : ∀ {x₁ x₂ y₁ y₂ z : K.Obj} {g₁ g₂ : K.Hom y₂ z} {f₁ f₂ : K.Hom y₁ y₂} {e₁ e₂ : K.Hom x₂ y₁}
        (p : g₁ = g₂) (Ψ : K.Hom2 f₁ f₂) (q : e₁ = e₂),
        K.hcomp (K.eqToHom₂ p) (K.hcomp Ψ (K.eqToHom₂ q)) =
          K.vcomp (K.eqToHom₂ (congr (congrArg K.comp₁ p) (congrArg (K.comp₁ f₂) q)))
            (K.hcomp (K.id₂ g₁) (K.hcomp Ψ (K.id₂ e₁))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ p Ψ q
      cases p; cases q
      rw [K.eqToHom₂_rfl, K.eqToHom₂_rfl, K.eqToHom₂_rfl, K.id_vcomp]
    -- Reassociate each of the 6 interchanger terms on LHS (`M_top`, `M_45'`, `M_23'`)
    -- and RHS (`M_top`, `M_23`, `M_45`) into the common parenthesization:
    have eL1 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                   (K.comp₁ (K.comp₁ (G.interSrc β₁ α₃) a2_1) a1_1) =
                 K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interSrc β₁ α₃) (K.comp₁ a2_1 a1_1)))
          rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁]))
          (K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2))
            (K.hcomp (K.whiskerR (G.interInv β₁ α₃) a2_1) (K.id₂ a1_1))) =
        K.vcomp M_top
          (K.eqToHom₂ (by
            change K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                     (K.comp₁ (K.comp₁ (G.interTgt β₁ α₃) a2_1) a1_1) =
                   K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interTgt β₁ α₃) (K.comp₁ a2_1 a1_1)))
            rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁])) := by
      -- First rewrite `G.whiskerR₂ (β₃•β₂) p₄.2 = b3 • b2_4`, then apply `hcomp_assoc_eq` twice!
      have hw := G.whiskerR₂_comp β₃ β₂ p₄.2
      have h1 := K.hcomp_eqToHom₂_left_comm hw (K.hcomp (K.whiskerR (G.interInv β₁ α₃) a2_1) (K.id₂ a1_1))
      have h2 := K.hcomp_assoc_eq (K.id₂ b3) (K.id₂ b2_4) (K.hcomp (K.whiskerR (G.interInv β₁ α₃) a2_1) (K.id₂ a1_1))
      rw [K.hcomp_id] at h2
      have h3 := K.hcomp_assoc_eq (G.interInv β₁ α₃) (K.id₂ a2_1) (K.id₂ a1_1)
      have h3' := congrArg (fun z => K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ b2_4) z)) h3
      simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at h3'
      have h21 := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ b3 b2_4 _))) h1
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc, h2, K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h21
      have h321 := congrArg (K.vcomp (K.eqToHom₂ (congrArg (fun x => K.comp₁ b3 (K.comp₁ b2_4 x)) (K.assoc₁ _ _ _)))) h21
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc] at h321
      erw [h3'] at h321
      rw [K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h321
      exact h321
    have eL2 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                   (K.comp₁ (K.comp₁ a3_2 (G.interSrc β₁ α₂)) a1_1) =
                 K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interSrc β₁ α₂) a1_1)))
          rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁]))
          (K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2))
            (K.hcomp (K.whiskerL a3_2 (G.interInv β₁ α₂)) (K.id₂ a1_1))) =
        K.vcomp M_45'
          (K.eqToHom₂ (by
            change K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                     (K.comp₁ (K.comp₁ a3_2 (G.interTgt β₁ α₂)) a1_1) =
                   K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interTgt β₁ α₂) a1_1)))
            rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁])) := by
      have hw := G.whiskerR₂_comp β₃ β₂ p₄.2
      have h1 := K.hcomp_eqToHom₂_left_comm hw (K.hcomp (K.whiskerL a3_2 (G.interInv β₁ α₂)) (K.id₂ a1_1))
      have h2 := K.hcomp_assoc_eq (K.id₂ b3) (K.id₂ b2_4) (K.hcomp (K.whiskerL a3_2 (G.interInv β₁ α₂)) (K.id₂ a1_1))
      rw [K.hcomp_id] at h2
      have h3 := K.hcomp_assoc_eq (K.id₂ a3_2) (G.interInv β₁ α₂) (K.id₂ a1_1)
      have h3' := congrArg (fun z => K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ b2_4) z)) h3
      simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at h3'
      have h21 := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ b3 b2_4 _))) h1
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc, h2, K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h21
      have h321 := congrArg (K.vcomp (K.eqToHom₂ (congrArg (fun x => K.comp₁ b3 (K.comp₁ b2_4 x)) (K.assoc₁ _ _ _)))) h21
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc] at h321
      erw [h3'] at h321
      rw [K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h321
      exact h321
    have eL3 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) a2_2)) (G.interSrc β₁ α₁) =
                 K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1)))
          unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁]))
          (K.hcomp (K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.id₂ a2_2)))
            (K.id₂ (G.interSrc β₁ α₁))) =
        K.vcomp M_23'
          (K.eqToHom₂ (by
            change K.comp₁ (K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) a2_2)) (G.interSrc β₁ α₁) =
                   K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1)))
            unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁])) := by
      have h1 := K.hcomp_assoc_eq (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.id₂ a2_2)) (K.id₂ (G.interSrc β₁ α₁))
      have h2 := K.hcomp_assoc_eq (G.interInv β₂ α₃) (K.id₂ a2_2) (K.id₂ (G.interSrc β₁ α₁))
      have h2' := congrArg (K.hcomp (K.id₂ b3)) h2
      simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at h2'
      have h21 := congrArg (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ b3) (K.assoc₁ _ _ _)))) h1
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc, h2', K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h21
      dsimp only [M_23']
      rw [K.hcomp_id b1_2 a1_1]
      exact h21
    -- Similarly for RHS (eR1, eR2, eR3):
    have eR1 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ b3 (K.comp₁ (K.comp₁ b2_4 (G.interSrc β₁ α₃)) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
                 K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interSrc β₁ α₃) (K.comp₁ a2_1 a1_1)))
          rw [G.whiskerL₂_comp, K.assoc₁]))
          (K.hcomp (K.id₂ b3) (K.hcomp (K.whiskerL b2_4 (G.interInv β₁ α₃))
            (K.id₂ (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))))) =
        K.vcomp M_top
          (K.eqToHom₂ (by
            change K.comp₁ b3 (K.comp₁ (K.comp₁ b2_4 (G.interTgt β₁ α₃)) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
                   K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interTgt β₁ α₃) (K.comp₁ a2_1 a1_1)))
            rw [G.whiskerL₂_comp, K.assoc₁])) := by
      have hw := G.whiskerL₂_comp p₁.1 α₂ α₁
      have h1 := K.hcomp_eqToHom₂_right_comm (K.whiskerL b2_4 (G.interInv β₁ α₃)) hw
      have h2 := K.hcomp_assoc_eq (K.id₂ b2_4) (G.interInv β₁ α₃) (K.id₂ (K.comp₁ a2_1 a1_1))
      have h21 := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ b2_4 _ _))) h1
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc] at h21
      erw [h2] at h21
      rw [K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h21
      have hL21 := congrArg (K.hcomp (K.id₂ b3)) h21
      simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hL21
      dsimp only [M_top]
      rw [K.hcomp_id a2_1 a1_1]
      exact hL21
    have eR2 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ b3 (K.comp₁ (K.comp₁ (G.interSrc β₂ α₃) b1_3) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
                 K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1)))
          rw [G.whiskerL₂_comp, K.assoc₁]))
          (K.hcomp (K.id₂ b3) (K.hcomp (K.whiskerR (G.interInv β₂ α₃) b1_3)
            (K.id₂ (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))))) =
        K.vcomp M_23
          (K.eqToHom₂ (by
            change K.comp₁ b3 (K.comp₁ (K.comp₁ (G.interTgt β₂ α₃) b1_3) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
                   K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1)))
            rw [G.whiskerL₂_comp, K.assoc₁])) := by
      have hw := G.whiskerL₂_comp p₁.1 α₂ α₁
      have h1 := K.hcomp_eqToHom₂_right_comm (K.whiskerR (G.interInv β₂ α₃) b1_3) hw
      have h2 := K.hcomp_assoc_eq (G.interInv β₂ α₃) (K.id₂ b1_3) (K.id₂ (K.comp₁ a2_1 a1_1))
      have h21 := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ _ b1_3 _))) h1
      rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, ← K.vcomp_assoc] at h21
      erw [h2] at h21
      rw [K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h21
      have hL21 := congrArg (K.hcomp (K.id₂ b3)) h21
      simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hL21
      dsimp only [M_23]
      rw [K.hcomp_id a2_1 a1_1]
      exact hL21
    have eR3 :
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.interSrc β₃ α₃) (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1)) =
                 K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1)))
          unfold GrayCore.interSrc; rw [K.assoc₁]))
          (K.hcomp (K.id₂ (G.interSrc β₃ α₃))
            (K.hcomp (K.id₂ b2_3) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1)))) =
        K.vcomp M_45
          (K.eqToHom₂ (by
            change K.comp₁ (G.interSrc β₃ α₃) (K.comp₁ b2_3 (K.comp₁ (G.interTgt β₁ α₂) a1_1)) =
                   K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interTgt β₁ α₂) a1_1)))
            unfold GrayCore.interSrc; rw [K.assoc₁])) := by
      have h1 := K.hcomp_assoc_eq (K.id₂ b3) (K.id₂ a3_3)
                   (K.hcomp (K.id₂ b2_3) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1)))
      rw [K.hcomp_id] at h1
      exact h1
    -- KEY INTERCHANGE LEMMA: `M_45' • M_23'` (with `assoc₁`) = `M_23 • M_45` (with `assoc₁`)!
    have hcomm : ∀ (q : K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1))) =
                        K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interTgt β₁ α₂) a1_1)))),
        K.vcomp M_45' (K.vcomp (K.eqToHom₂ q) M_23') =
        K.vcomp (K.eqToHom₂ (by
          change K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1))) =
                 K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interSrc β₁ α₂) a1_1)))
          unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁]))
          (K.vcomp M_23
            (K.vcomp (K.eqToHom₂ (by
              change K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1))) =
                     K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1)))
              unfold GrayCore.interSrc GrayCore.interTgt; rw [K.assoc₁, K.assoc₁]))
              (K.vcomp M_45
                (K.eqToHom₂ (by
                  change K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1))) =
                         K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interTgt β₁ α₂) a1_1)))
                  unfold GrayCore.interTgt; rw [K.assoc₁, K.assoc₁]))))) := by
      intro q
      -- Both sides equal `K.id₂ b3 ⋆ (G.interInv β₂ α₃ ⋆ (G.interInv β₁ α₂ ⋆ K.id₂ a1_1))` conjugated by `assoc₁`!
      let M_both := K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1)))
      -- Show LHS = `eqToHom₂ ∘ M_both ∘ eqToHom₂` and RHS = `eqToHom₂ ∘ M_both ∘ eqToHom₂`!
      have hL_both :
          K.vcomp M_45'
            (K.vcomp (K.eqToHom₂ (by
              change K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1))) =
                     K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interTgt β₁ α₂) a1_1)))
              unfold GrayCore.interSrc GrayCore.interTgt; rw [K.assoc₁, K.assoc₁]))
              M_23') =
          K.vcomp (K.eqToHom₂ (by
            change K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ (G.interSrc β₁ α₂) a1_1)) =
                   K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interSrc β₁ α₂) a1_1)))
            unfold GrayCore.interSrc; rw [K.assoc₁]))
            (K.vcomp M_both
              (K.eqToHom₂ (by
                change K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1))) =
                       K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ (G.interTgt β₁ α₂) a1_1))
                unfold GrayCore.interTgt; rw [K.assoc₁ a2_2 b1_2 a1_1]))) := by
        -- Factor `M_both = (id b3 ⋆ (id (interSrc β₂ α₃) ⋆ (interInv β₁ α₂ ⋆ id a1_1))) • (id b3 ⋆ (interInv β₂ α₃ ⋆ id (interTgt β₁ α₂ • a1_1)))`
        have hM : M_both =
            K.vcomp (K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ (G.interSrc β₂ α₃)) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1))))
                    (K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.id₂ (K.comp₁ (G.interTgt β₁ α₂) a1_1)))) := by
          dsimp only [M_both]
          rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp, K.vcomp_id]
        rw [hM]
        simp only [K.vcomp_assoc]
        have hA := K.hcomp_assoc_eq (K.id₂ b2_4) (K.id₂ a3_2) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1))
        rw [K.hcomp_id] at hA
        have hA' := congrArg (K.hcomp (K.id₂ b3)) hA
        simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hA'
        have hC := K.hcomp_eqToHom₂_right_comm (G.interInv β₂ α₃) (K.assoc₁ a2_2 b1_2 a1_1).symm
        have hC' := congrArg (K.hcomp (K.id₂ b3)) hC
        simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hC'
        rw [← K.hcomp_id a2_2 (K.comp₁ b1_2 a1_1), ← K.hcomp_id b1_2 a1_1] at hC'
        rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ (G.interSrc β₂ α₃)) _))]
        erw [hA']
        simp only [K.vcomp_assoc]
        rw [← hC', ← K.vcomp_assoc (K.eqToHom₂ _), K.vcomp_eqToHom₂_eq]
      have hR_both :
          K.vcomp M_23
            (K.vcomp (K.eqToHom₂ (by
              change K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1))) =
                     K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1)))
              unfold GrayCore.interSrc GrayCore.interTgt; rw [K.assoc₁, K.assoc₁]))
              M_45) =
          K.vcomp (K.eqToHom₂ (by
            change K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ (G.interSrc β₁ α₂) a1_1)) =
                   K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1)))
            unfold GrayCore.interSrc; rw [K.assoc₁ b1_3 a2_1 a1_1]))
            (K.vcomp M_both
              (K.eqToHom₂ (by
                change K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interTgt β₁ α₂) a1_1))) =
                       K.comp₁ b3 (K.comp₁ (G.interTgt β₂ α₃) (K.comp₁ (G.interTgt β₁ α₂) a1_1))
                unfold GrayCore.interTgt; rw [K.assoc₁ a3_3 b2_3]))) := by
        have hM : M_both =
            K.vcomp (K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) (K.id₂ (K.comp₁ (G.interSrc β₁ α₂) a1_1))))
                    (K.hcomp (K.id₂ b3) (K.hcomp (K.id₂ (G.interTgt β₂ α₃)) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1)))) := by
          dsimp only [M_both]
          rw [K.interchange, K.id_vcomp, K.interchange, K.vcomp_id, K.id_vcomp]
        rw [hM]
        simp only [K.vcomp_assoc]
        have hA := K.hcomp_eqToHom₂_right_comm (G.interInv β₂ α₃) (K.assoc₁ b1_3 a2_1 a1_1)
        have hA' := congrArg (K.hcomp (K.id₂ b3)) hA
        simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hA'
        rw [← K.hcomp_id b1_3 (K.comp₁ a2_1 a1_1), ← K.hcomp_id a2_1 a1_1] at hA'
        have hB := K.hcomp_assoc_inv_eq (K.id₂ a3_3) (K.id₂ b2_3) (K.hcomp (G.interInv β₁ α₂) (K.id₂ a1_1))
        rw [K.hcomp_id] at hB
        have hB' := congrArg (K.hcomp (K.id₂ b3)) hB
        simp only [Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂] at hB'
        rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ b3) (K.hcomp (G.interInv β₂ α₃) _))]
        erw [hA']
        simp only [K.vcomp_assoc]
        erw [← hB']
        rw [← K.vcomp_assoc (K.eqToHom₂ _), K.vcomp_eqToHom₂_eq]
      rw [hL_both, ← K.vcomp_assoc (K.eqToHom₂ _) M_45, ← K.vcomp_assoc M_23, hR_both]
      simp only [K.vcomp_assoc]
      rw [K.vcomp_eqToHom₂_eq, Strict2Cat.vcomp_eqToHom₂_assoc]
    have pL1 : K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                 (K.comp₁ (K.comp₁ (G.interSrc β₁ α₃) a2_1) a1_1) =
               K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interSrc β₁ α₃) (K.comp₁ a2_1 a1_1))) := by
      rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁]
    have pL2 : K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β₃ β₂) p₄.2)
                 (K.comp₁ (K.comp₁ a3_2 (G.interSrc β₁ α₂)) a1_1) =
               K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ a3_2 (K.comp₁ (G.interSrc β₁ α₂) a1_1))) := by
      rw [G.whiskerR₂_comp, K.assoc₁, K.assoc₁]
    have pL3 : K.comp₁ (K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) a2_2)) (G.interSrc β₁ α₁) =
               K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ a2_2 (K.comp₁ b1_2 a1_1))) := by
      unfold GrayCore.interSrc; rw [K.assoc₁, K.assoc₁]
    have pR1 : K.comp₁ b3 (K.comp₁ (K.comp₁ b2_4 (G.interSrc β₁ α₃)) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
               K.comp₁ b3 (K.comp₁ b2_4 (K.comp₁ (G.interSrc β₁ α₃) (K.comp₁ a2_1 a1_1))) := by
      rw [G.whiskerL₂_comp, K.assoc₁]
    have pR2 : K.comp₁ b3 (K.comp₁ (K.comp₁ (G.interSrc β₂ α₃) b1_3) (G.whiskerL₂ p₁.1 ((G.hom a b).comp₁ α₂ α₁))) =
               K.comp₁ b3 (K.comp₁ (G.interSrc β₂ α₃) (K.comp₁ b1_3 (K.comp₁ a2_1 a1_1))) := by
      rw [G.whiskerL₂_comp, K.assoc₁]
    have pR3 : K.comp₁ (G.interSrc β₃ α₃) (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1)) =
               K.comp₁ b3 (K.comp₁ a3_3 (K.comp₁ b2_3 (K.comp₁ (G.interSrc β₁ α₂) a1_1))) := by
      unfold GrayCore.interSrc; rw [K.assoc₁]
    dsimp only [K] at eL1 eL2 eL3 eR1 eR2 eR3 hcomm M_top M_23 M_45 M_23' M_45' pL1 pL2 pL3 pR1 pR2 pR3
    simp only [Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    conv =>
      lhs
      rw [Strict2Cat.eqToHom₂_split _ pL1, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pL1), eL1]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rw [Strict2Cat.eqToHom₂_split _ pL2, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pL2), eL2]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rw [Strict2Cat.eqToHom₂_split _ pL3, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pL3), eL3]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    conv =>
      rhs
      rw [Strict2Cat.eqToHom₂_split _ pR1, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pR1), eR1]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rw [Strict2Cat.eqToHom₂_split _ pR2, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pR2), eR2]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rw [Strict2Cat.eqToHom₂_split _ pR3, (G.hom a c).vcomp_assoc,
          ← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ pR3), eR3]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    congr 1; congr 1
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ _) M_23',
        ← (G.hom a c).vcomp_assoc M_45', hcomm _]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  map_leftUnitor := by
    intro p₁ p₂ r
    change (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).eqToHom₂ ((G.hom b c).id_comp₁ r.1)) p₂.2)
                            (G.whiskerL₃ p₁.1 ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ r.2))))
             ((G.hom a c).vcomp (G.compMapCompHom ((G.hom b c).id₁ p₂.1) r.1 ((G.hom a b).id₁ p₂.2) r.2)
               ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ (G.compMap_id_eq p₂.1 p₂.2)) ((G.hom a c).id₂ (G.interSrc r.1 r.2)))) =
           (G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.interSrc r.1 r.2))
    rw [G.whiskerR₃_eqToHom₂, G.whiskerL₃_eqToHom₂, (G.hom a c).hcomp_eqToHom₂_eq, (G.hom a c).whiskerR_eqToHom₂]
    unfold compMapCompHom
    rw [G.interInv_id_right r.1 p₂.2, (G.hom a c).whiskerR_eqToHom₂, (G.hom a c).whiskerL_eqToHom₂]
    simp only [(G.hom a c).vcomp_eqToHom₂_eq]
  map_rightUnitor := by
    intro p₁ p₂ r
    change (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).eqToHom₂ ((G.hom b c).comp₁_id r.1)) p₂.2)
                            (G.whiskerL₃ p₁.1 ((G.hom a b).eqToHom₂ ((G.hom a b).comp₁_id r.2))))
             ((G.hom a c).vcomp (G.compMapCompHom r.1 ((G.hom b c).id₁ p₁.1) r.2 ((G.hom a b).id₁ p₁.2))
               ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interSrc r.1 r.2)) ((G.hom a c).eqToHom₂ (G.compMap_id_eq p₁.1 p₁.2)))) =
           (G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.interSrc r.1 r.2))
    rw [G.whiskerR₃_eqToHom₂, G.whiskerL₃_eqToHom₂, (G.hom a c).hcomp_eqToHom₂_eq, (G.hom a c).whiskerL_eqToHom₂]
    unfold compMapCompHom
    rw [G.interInv_id_left p₁.1 r.2, (G.hom a c).whiskerR_eqToHom₂, (G.hom a c).whiskerL_eqToHom₂]
    simp only [(G.hom a c).vcomp_eqToHom₂_eq]

/-- **Unit Pseudofunctor** `I_a : 𝟏 → Hom(a, a)` of a `GrayCategory G`. -/
abbrev unitPseudofunctor (G : GrayCategory) (a : G.Obj) :
    Pseudofunctor Bicategory.terminal (Bicategory.ofStrict2Cat (G.hom a a)) where
  mapObj _ := G.id₁ a
  mapHom _ := (G.hom a a).id₁ (G.id₁ a)
  mapHom2 _ := (G.hom a a).id₂ ((G.hom a a).id₁ (G.id₁ a))
  map_id₂ _ := rfl
  map_vcomp _ _ := ((G.hom a a).id_vcomp _).symm
  mapCompHom _ _ := (G.hom a a).eqToHom₂ ((G.hom a a).id_comp₁ _)
  mapCompInv _ _ := (G.hom a a).eqToHom₂ ((G.hom a a).id_comp₁ _).symm
  mapComp_inv_hom _ _ := (G.hom a a).vcomp_eqToHom₂_cancel_left _
  mapComp_hom_inv _ _ := (G.hom a a).vcomp_eqToHom₂_cancel_right _
  mapComp_natural _ _ := by
    let K := G.hom a a
    change K.vcomp (K.id₂ _) (K.eqToHom₂ _) = K.vcomp (K.eqToHom₂ _) (K.hcomp (K.id₂ _) (K.id₂ _))
    rw [K.hcomp_id, K.id_vcomp, K.vcomp_id]
  mapIdHom _ := (G.hom a a).id₂ _
  mapIdInv _ := (G.hom a a).id₂ _
  mapId_inv_hom _ := (G.hom a a).id_vcomp _
  mapId_hom_inv _ := (G.hom a a).id_vcomp _
  map_assoc _ _ _ := by
    let K := G.hom a a
    change K.vcomp (K.id₂ _) (K.vcomp (K.eqToHom₂ _) (K.hcomp (K.eqToHom₂ _) (K.id₂ _))) =
           K.vcomp (K.eqToHom₂ _) (K.vcomp (K.hcomp (K.id₂ _) (K.eqToHom₂ _)) (K.eqToHom₂ _))
    rw [K.id_vcomp, K.whiskerR_eqToHom₂, K.whiskerL_eqToHom₂,
        K.vcomp_eqToHom₂_eq, K.vcomp_eqToHom₂_eq, K.vcomp_eqToHom₂_eq]
  map_leftUnitor _ := by
    let K := G.hom a a
    change K.vcomp (K.id₂ _) (K.vcomp (K.eqToHom₂ _) (K.hcomp (K.id₂ _) (K.id₂ _))) =
           K.eqToHom₂ (K.id_comp₁ _)
    rw [K.hcomp_id, K.vcomp_id, K.id_vcomp]
  map_rightUnitor _ := by
    let K := G.hom a a
    change K.vcomp (K.id₂ _) (K.vcomp (K.eqToHom₂ _) (K.hcomp (K.id₂ _) (K.id₂ _))) =
           K.eqToHom₂ (K.comp₁_id _)
    rw [K.hcomp_id, K.vcomp_id, K.id_vcomp]

end GrayCategory

/-! ## 3. `IsEqToHom₂` Calculus & Strict Pseudonatural Adjoint Equivalence Builder -/

namespace Strict2Cat

/-- Predicate characterizing 2-cells in a strict 2-category that are canonical
equality coercions `K.eqToHom₂ h`. By proof irrelevance, any two parallel
2-cells satisfying `IsEqToHom₂` are propositionally equal. -/
def IsEqToHom₂ (K : Strict2Cat) {a b : K.Obj} {f g : K.Hom a b}
    (Φ : K.Hom2 f g) : Prop :=
  ∃ h : f = g, Φ = K.eqToHom₂ h

theorem IsEqToHom₂.eq {K : Strict2Cat} {a b : K.Obj} {f g : K.Hom a b}
    {Φ Ψ : K.Hom2 f g} (h1 : K.IsEqToHom₂ Φ) (h2 : K.IsEqToHom₂ Ψ) : Φ = Ψ := by
  rcases h1 with ⟨p, rfl⟩
  rcases h2 with ⟨q, rfl⟩
  rfl

theorem isEqToHom₂_eqToHom₂ (K : Strict2Cat) {a b : K.Obj} {f g : K.Hom a b}
    (h : f = g) : K.IsEqToHom₂ (K.eqToHom₂ h) :=
  ⟨h, rfl⟩

theorem isEqToHom₂_id₂ (K : Strict2Cat) {a b : K.Obj} (f : K.Hom a b) :
    K.IsEqToHom₂ (K.id₂ f) :=
  ⟨rfl, rfl⟩

theorem IsEqToHom₂.vcomp {K : Strict2Cat} {a b : K.Obj} {f g h : K.Hom a b}
    {Ψ : K.Hom2 g h} {Φ : K.Hom2 f g}
    (hΨ : K.IsEqToHom₂ Ψ) (hΦ : K.IsEqToHom₂ Φ) :
    K.IsEqToHom₂ (K.vcomp Ψ Φ) := by
  rcases hΨ with ⟨q, rfl⟩
  rcases hΦ with ⟨p, rfl⟩
  exact ⟨p.trans q, K.vcomp_eqToHom₂_eq q p⟩

theorem IsEqToHom₂.hcomp {K : Strict2Cat} {a b c : K.Obj}
    {g₁ g₂ : K.Hom b c} {f₁ f₂ : K.Hom a b}
    {Ψ : K.Hom2 g₁ g₂} {Φ : K.Hom2 f₁ f₂}
    (hΨ : K.IsEqToHom₂ Ψ) (hΦ : K.IsEqToHom₂ Φ) :
    K.IsEqToHom₂ (K.hcomp Ψ Φ) := by
  rcases hΨ with ⟨q, rfl⟩
  rcases hΦ with ⟨p, rfl⟩
  exact ⟨congr (congrArg K.comp₁ q) p, K.hcomp_eqToHom₂_eq q p⟩

/-- Conjugation by `eqToHom₁` inverts cleanly via `cases pa; cases pb`. -/
theorem conj_eqToHom₁_symm (K : Strict2Cat) {a₁ a₂ b₁ b₂ : K.Obj}
    (pa : a₁ = a₂) (pb : b₁ = b₂)
    {u₁ u₂ : K.Hom a₁ b₁} {v₁ v₂ : K.Hom a₂ b₂}
    (Φ : K.Hom2 u₁ u₂) (Ψ : K.Hom2 v₁ v₂)
    (q₁ : K.comp₁ (K.eqToHom₁ pb) u₂ = K.comp₁ v₂ (K.eqToHom₁ pa))
    (q₂ : K.comp₁ (K.eqToHom₁ pb) u₁ = K.comp₁ v₁ (K.eqToHom₁ pa))
    (r₁ : K.comp₁ (K.eqToHom₁ pb.symm) v₂ = K.comp₁ u₂ (K.eqToHom₁ pa.symm))
    (r₂ : K.comp₁ (K.eqToHom₁ pb.symm) v₁ = K.comp₁ u₁ (K.eqToHom₁ pa.symm))
    (h : K.vcomp (K.eqToHom₂ q₁) (K.hcomp (K.id₂ (K.eqToHom₁ pb)) Φ) =
         K.vcomp (K.hcomp Ψ (K.id₂ (K.eqToHom₁ pa))) (K.eqToHom₂ q₂)) :
    K.vcomp (K.eqToHom₂ r₁) (K.hcomp (K.id₂ (K.eqToHom₁ pb.symm)) Ψ) =
      K.vcomp (K.hcomp Φ (K.id₂ (K.eqToHom₁ pa.symm))) (K.eqToHom₂ r₂) := by
  cases pa
  cases pb
  have hR : K.hcomp Ψ (K.id₂ (K.id₁ a₁)) =
      K.vcomp (K.eqToHom₂ (K.comp₁_id v₂).symm) (K.vcomp Ψ (K.eqToHom₂ (K.comp₁_id v₁))) := by
    have h1 := K.hcomp_id_right Ψ
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id v₂).symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  have hR' : K.hcomp Φ (K.id₂ (K.id₁ a₁)) =
      K.vcomp (K.eqToHom₂ (K.comp₁_id u₂).symm) (K.vcomp Φ (K.eqToHom₂ (K.comp₁_id u₁))) := by
    have h1 := K.hcomp_id_right Φ
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id u₂).symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  -- Extract Φ = eqToHom₂ • Ψ • eqToHom₂ from h
  have hL1 : K.hcomp (K.id₂ (K.id₁ b₁)) Φ =
      K.vcomp (K.eqToHom₂ (K.id_comp₁ u₂).symm) (K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ u₁))) := by
    have h1 := K.id_hcomp Φ
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (K.id_comp₁ u₂).symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  have hL2 : K.hcomp (K.id₂ (K.id₁ b₁)) Ψ =
      K.vcomp (K.eqToHom₂ (K.id_comp₁ v₂).symm) (K.vcomp Ψ (K.eqToHom₂ (K.id_comp₁ v₁))) := by
    have h1 := K.id_hcomp Ψ
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (K.id_comp₁ v₂).symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at q₁ q₂ r₁ r₂ h ⊢
  rw [hL1, hR] at h
  simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_assoc, K.vcomp_eqToHom₂_eq] at h
  have hΦ : Φ = K.vcomp (K.eqToHom₂ (by
      have := (K.id_comp₁ u₂).symm.trans (q₁.trans (K.comp₁_id v₂)); exact this.symm))
    (K.vcomp Ψ (K.eqToHom₂ (by
      have := (K.id_comp₁ u₁).symm.trans (q₂.trans (K.comp₁_id v₁)); exact this))) := by
    have h1 := congrArg (fun z => K.vcomp (K.eqToHom₂ (by
      have := (K.id_comp₁ u₂).symm.trans q₁; exact this.symm))
      (K.vcomp z (K.eqToHom₂ (K.id_comp₁ u₁).symm))) h
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_assoc, K.vcomp_eqToHom₂_eq,
      K.eqToHom₂_rfl, K.id_vcomp, K.vcomp_id] at h1
    exact h1
  rw [hL2, hR', hΦ]
  simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_assoc, K.vcomp_eqToHom₂_eq]

end Strict2Cat

/-- Generic constructor for a `PseudonaturalAdjointEquiv` between pseudofunctors
into a strict 2-category `Bicategory.ofStrict2Cat K`, given object-level equalities
`p a : F.mapObj a = G.mapObj a` and `toFun` coherence data. All inverse coherence
laws, unit/counit modifications, and adjoint triangle identities are discharged
automatically via `Strict2Cat.conj_eqToHom₁_symm` and `Strict2Cat.IsEqToHom₂`. -/
def mkStrictPseudonaturalAdjointEquiv {B : Bicategory} {K : Strict2Cat}
    {F G : Pseudofunctor B (Bicategory.ofStrict2Cat K)}
    (p : ∀ a : B.Obj, F.mapObj a = G.mapObj a)
    (homEq : ∀ {a b : B.Obj} (f : B.Hom a b),
      K.comp₁ (K.eqToHom₁ (p b)) (F.mapHom f) = K.comp₁ (G.mapHom f) (K.eqToHom₁ (p a)))
    (to_nat_naturality : ∀ {a b : B.Obj} {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂),
      K.vcomp (K.hcomp (G.mapHom2 α) (K.id₂ (K.eqToHom₁ (p a)))) (K.eqToHom₂ (homEq f₁)) =
        K.vcomp (K.eqToHom₂ (homEq f₂)) (K.hcomp (K.id₂ (K.eqToHom₁ (p b))) (F.mapHom2 α)))
    (to_nat_id : ∀ a : B.Obj,
      K.vcomp (K.hcomp (G.mapIdHom a) (K.id₂ (K.eqToHom₁ (p a))))
        (K.vcomp (K.eqToHom₂ (K.id_comp₁ (K.eqToHom₁ (p a))).symm)
                 (K.eqToHom₂ (K.comp₁_id (K.eqToHom₁ (p a))))) =
      K.vcomp (K.eqToHom₂ (homEq (B.id₁ a)))
        (K.hcomp (K.id₂ (K.eqToHom₁ (p a))) (F.mapIdHom a)))
    (to_nat_comp : ∀ {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b),
      K.vcomp (K.eqToHom₂ (homEq (B.comp₁ g f)))
        (K.hcomp (K.id₂ (K.eqToHom₁ (p c))) (F.mapCompHom g f)) =
      K.vcomp (K.hcomp (G.mapCompHom g f) (K.id₂ (K.eqToHom₁ (p a))))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ (G.mapHom g) (G.mapHom f) (K.eqToHom₁ (p a))).symm)
          (K.vcomp (K.hcomp (K.id₂ (G.mapHom g)) (K.eqToHom₂ (homEq f)))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ (G.mapHom g) (K.eqToHom₁ (p b)) (F.mapHom f)))
              (K.vcomp (K.hcomp (K.eqToHom₂ (homEq g)) (K.id₂ (F.mapHom f)))
                (K.eqToHom₂ (K.assoc₁ (K.eqToHom₁ (p c)) (F.mapHom g) (F.mapHom f)).symm)))))) :
    PseudonaturalAdjointEquiv F G :=
  let homEqInv : ∀ {a b : B.Obj} (f : B.Hom a b),
      K.comp₁ (K.eqToHom₁ (p b).symm) (G.mapHom f) = K.comp₁ (F.mapHom f) (K.eqToHom₁ (p a).symm) := by
    intro a b f
    have h := congrArg (fun x => K.comp₁ (K.eqToHom₁ (p b).symm) (K.comp₁ x (K.eqToHom₁ (p a).symm))) (homEq f)
    have hL : K.comp₁ (K.eqToHom₁ (p b).symm) (K.comp₁ (K.comp₁ (K.eqToHom₁ (p b)) (F.mapHom f)) (K.eqToHom₁ (p a).symm)) =
        K.comp₁ (F.mapHom f) (K.eqToHom₁ (p a).symm) := by
      rw [K.assoc₁ (K.eqToHom₁ (p b)), ← K.assoc₁ (K.eqToHom₁ (p b).symm),
          K.toStrict2CatCore.eqToHom₁_trans (p b) (p b).symm]
      exact K.id_comp₁ _
    have hR : K.comp₁ (K.eqToHom₁ (p b).symm) (K.comp₁ (K.comp₁ (G.mapHom f) (K.eqToHom₁ (p a))) (K.eqToHom₁ (p a).symm)) =
        K.comp₁ (K.eqToHom₁ (p b).symm) (G.mapHom f) := by
      rw [K.assoc₁ (G.mapHom f), K.toStrict2CatCore.eqToHom₁_trans (p a).symm (p a)]
      exact congrArg (K.comp₁ _) (K.comp₁_id _)
    rw [hL, hR] at h
    exact h.symm
  let toF : PseudonaturalTrans F G := {
    app := fun a => K.eqToHom₁ (p a)
    natHom := fun f => K.eqToHom₂ (homEq f)
    natInv := fun f => K.eqToHom₂ (homEq f).symm
    nat_inv_hom := fun f => K.vcomp_eqToHom₂_cancel_left (homEq f)
    nat_hom_inv := fun f => K.vcomp_eqToHom₂_cancel_right (homEq f)
    nat_naturality := fun α => to_nat_naturality α
    nat_id := fun a => to_nat_id a
    nat_comp := fun g f => to_nat_comp g f
  }
  let invF : PseudonaturalTrans G F := {
    app := fun a => K.eqToHom₁ (p a).symm
    natHom := fun f => K.eqToHom₂ (homEqInv f)
    natInv := fun f => K.eqToHom₂ (homEqInv f).symm
    nat_inv_hom := fun f => K.vcomp_eqToHom₂_cancel_left (homEqInv f)
    nat_hom_inv := fun f => K.vcomp_eqToHom₂_cancel_right (homEqInv f)
    nat_naturality := fun {a b} {f₁ f₂} α => by
      exact (K.conj_eqToHom₁_symm (p a) (p b) (F.mapHom2 α) (G.mapHom2 α)
        (homEq f₂) (homEq f₁) (homEqInv f₂) (homEqInv f₁) (to_nat_naturality α).symm).symm
    nat_id := fun a => by
      dsimp only [Bicategory.ofStrict2Cat]
      have h1 := to_nat_id a
      rw [K.vcomp_eqToHom₂_eq] at h1
      have h2 := K.conj_eqToHom₁_symm (p a) (p a) (F.mapIdHom a) (G.mapIdHom a)
        (homEq (B.id₁ a))
        ((K.comp₁_id (K.eqToHom₁ (p a))).trans (K.id_comp₁ (K.eqToHom₁ (p a))).symm)
        (homEqInv (B.id₁ a))
        ((K.comp₁_id (K.eqToHom₁ (p a).symm)).trans (K.id_comp₁ (K.eqToHom₁ (p a).symm)).symm)
        h1.symm
      rw [K.vcomp_eqToHom₂_eq]
      exact h2.symm
    nat_comp := fun {a b c} g f => by
      dsimp only [Bicategory.ofStrict2Cat]
      have h1 := to_nat_comp g f
      rw [K.whiskerL_eqToHom₂, K.whiskerR_eqToHom₂] at h1
      simp only [K.vcomp_eqToHom₂_eq] at h1
      have hq2 : K.comp₁ (K.eqToHom₁ (p c)) (K.comp₁ (F.mapHom g) (F.mapHom f)) =
          K.comp₁ (K.comp₁ (G.mapHom g) (G.mapHom f)) (K.eqToHom₁ (p a)) := by
        rw [← K.assoc₁, homEq g, K.assoc₁, homEq f, ← K.assoc₁]
      have hr2 : K.comp₁ (K.eqToHom₁ (p c).symm) (K.comp₁ (G.mapHom g) (G.mapHom f)) =
          K.comp₁ (K.comp₁ (F.mapHom g) (F.mapHom f)) (K.eqToHom₁ (p a).symm) := by
        rw [← K.assoc₁, homEqInv g, K.assoc₁, homEqInv f, ← K.assoc₁]
      have h2 := K.conj_eqToHom₁_symm (p a) (p c) (F.mapCompHom g f) (G.mapCompHom g f)
        (homEq (B.comp₁ g f)) hq2 (homEqInv (B.comp₁ g f)) hr2 h1
      rw [K.whiskerL_eqToHom₂, K.whiskerR_eqToHom₂]
      simp only [K.vcomp_eqToHom₂_eq]
      exact h2
  }
  {
    toFun := toF
    invFun := invF
    unit := {
      hom := {
        app := fun a => K.eqToHom₂ (by
          change K.id₁ (F.mapObj a) = K.comp₁ (K.eqToHom₁ (p a).symm) (K.eqToHom₁ (p a))
          rw [K.toStrict2CatCore.eqToHom₁_trans (p a) (p a).symm]; rfl)
        naturality := fun f => by
          apply Strict2Cat.IsEqToHom₂.eq
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_eqToHom₂ _))
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
                  (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                    (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
                      (K.isEqToHom₂_eqToHom₂ _)))))
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
      }
      inv := {
        app := fun a => K.eqToHom₂ (by
          change K.comp₁ (K.eqToHom₁ (p a).symm) (K.eqToHom₁ (p a)) = K.id₁ (F.mapObj a)
          rw [K.toStrict2CatCore.eqToHom₁_trans (p a) (p a).symm]; rfl)
        naturality := fun f => by
          apply Strict2Cat.IsEqToHom₂.eq
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
                  (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                    (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
                      (K.isEqToHom₂_eqToHom₂ _)))))
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
      }
      inv_hom := fun a => K.vcomp_eqToHom₂_cancel_left _
      hom_inv := fun a => K.vcomp_eqToHom₂_cancel_right _
    }
    counit := {
      hom := {
        app := fun a => K.eqToHom₂ (by
          change K.comp₁ (K.eqToHom₁ (p a)) (K.eqToHom₁ (p a).symm) = K.id₁ (G.mapObj a)
          rw [K.toStrict2CatCore.eqToHom₁_trans (p a).symm (p a)]; rfl)
        naturality := fun f => by
          apply Strict2Cat.IsEqToHom₂.eq
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
                  (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                    (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
                      (K.isEqToHom₂_eqToHom₂ _)))))
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
      }
      inv := {
        app := fun a => K.eqToHom₂ (by
          change K.id₁ (G.mapObj a) = K.comp₁ (K.eqToHom₁ (p a)) (K.eqToHom₁ (p a).symm)
          rw [K.toStrict2CatCore.eqToHom₁_trans (p a).symm (p a)]; rfl)
        naturality := fun f => by
          apply Strict2Cat.IsEqToHom₂.eq
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_eqToHom₂ _))
          · exact Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
                  (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
                    (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
                      (K.isEqToHom₂_eqToHom₂ _)))))
              (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
      }
      inv_hom := fun a => K.vcomp_eqToHom₂_cancel_left _
      hom_inv := fun a => K.vcomp_eqToHom₂_cancel_right _
    }
    triangle_left := fun a => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
            (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
                (K.isEqToHom₂_eqToHom₂ _))))
      · exact K.isEqToHom₂_id₂ _
    triangle_right := fun a => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_id₂ _) (K.isEqToHom₂_eqToHom₂ _))
            (Strict2Cat.IsEqToHom₂.vcomp (K.isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.vcomp (Strict2Cat.IsEqToHom₂.hcomp (K.isEqToHom₂_eqToHom₂ _) (K.isEqToHom₂_id₂ _))
                (K.isEqToHom₂_eqToHom₂ _))))
      · exact K.isEqToHom₂_id₂ _
  }

/-! ## 4. Inverse Gray Interchanger Whiskering Laws (Inverting G7, G8, G9) -/

namespace GrayCategory

theorem isEqToHom₂_whiskerL₃ (G : GrayCategory) {a b c : G.Obj} (g : G.Hom₁ b c)
    {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂} {Φ : G.Hom₃ α₁ α₂}
    (hΦ : (G.hom a b).IsEqToHom₂ Φ) :
    (G.hom a c).IsEqToHom₂ (G.whiskerL₃ g Φ) := by
  rcases hΦ with ⟨p, rfl⟩
  exact ⟨congrArg (G.whiskerL₂ g) p, G.whiskerL₃_eqToHom₂ g p⟩

theorem isEqToHom₂_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} {Ψ : G.Hom₃ β₁ β₂}
    (hΨ : (G.hom b c).IsEqToHom₂ Ψ) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.whiskerR₃ Ψ f) := by
  rcases hΨ with ⟨p, rfl⟩
  exact ⟨congrArg (fun x => G.whiskerR₂ x f) p, G.whiskerR₃_eqToHom₂ p f⟩

/-- Inverse of **(G7)**: `Σ⁻¹_{h ◁ β, α} ≃ h ◁₃ Σ⁻¹_{β, α}`. -/
theorem interInv_whiskerL (G : GrayCategory) {a b c d : G.Obj} (h : G.Hom₁ c d)
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (G.hom a d).vcomp
      ((G.hom a d).eqToHom₂ (G.interSrc_whiskerL h β α))
      ((G.hom a d).whiskerL (G.eqToHom₂ (G.assoc₁ h g' f'))
        (G.interInv (G.whiskerL₂ h β) α)) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR (G.whiskerL₃ h (G.interInv β α))
        (G.eqToHom₂ (G.assoc₁ h g f)))
      ((G.hom a d).eqToHom₂ (G.interTgt_whiskerL h β α)) := by
  let K := G.hom a d
  have hg7 := G.inter_whiskerL h β α
  have h1 := congrArg (fun z =>
    K.vcomp (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
      (K.vcomp z (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.interInv (G.whiskerL₂ h β) α)))) hg7
  have hL :
      K.vcomp (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.vcomp (K.vcomp (K.eqToHom₂ (G.interTgt_whiskerL h β α))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.inter (G.whiskerL₂ h β) α)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.interInv (G.whiskerL₂ h β) α))) =
      K.vcomp (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.eqToHom₂ (G.interTgt_whiskerL h β α)) := by
    rw [K.vcomp_assoc (K.eqToHom₂ (G.interTgt_whiskerL h β α))]
    have hc : K.vcomp (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.inter (G.whiskerL₂ h β) α))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.interInv (G.whiskerL₂ h β) α)) =
        K.id₂ _ := by
      rw [← K.whiskerL_vcomp, G.inter_comp_inv, K.whiskerL_id]
    rw [hc, K.vcomp_id]
  have hR :
      K.vcomp (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.vcomp (K.vcomp (K.whiskerR (G.whiskerL₃ h (G.inter β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
          (K.eqToHom₂ (G.interSrc_whiskerL h β α)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.interInv (G.whiskerL₂ h β) α))) =
      K.vcomp (K.eqToHom₂ (G.interSrc_whiskerL h β α))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ h g' f')) (G.interInv (G.whiskerL₂ h β) α)) := by
    rw [← K.vcomp_assoc (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) _),
        ← K.vcomp_assoc (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) _)]
    have hc : K.vcomp (K.whiskerR (G.whiskerL₃ h (G.interInv β α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.whiskerR (G.whiskerL₃ h (G.inter β α)) (G.eqToHom₂ (G.assoc₁ h g f))) = K.id₂ _ := by
      rw [← K.whiskerR_vcomp, ← G.whiskerL₃_vcomp, G.inter_inv_comp, G.whiskerL₃_id, K.whiskerR_id]
    rw [hc, K.id_vcomp]
  change _ = _ at h1
  rw [hL, hR] at h1
  exact h1.symm

/-- Inverse of **(G8)**: `Σ⁻¹_{β, α ▷ e} ≃ Σ⁻¹_{β, α} ▷₃ e`. -/
theorem interInv_whiskerR (G : GrayCategory) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') (e : G.Hom₁ z a) :
    (G.hom z c).vcomp
      ((G.hom z c).eqToHom₂ (G.interSrc_whiskerR β α e))
      ((G.hom z c).whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e))
        (G.whiskerR₃ (G.interInv β α) e)) =
    (G.hom z c).vcomp
      ((G.hom z c).whiskerR (G.interInv β (G.whiskerR₂ α e))
        (G.eqToHom₂ (G.assoc₁ g f e)))
      ((G.hom z c).eqToHom₂ (G.interTgt_whiskerR β α e)) := by
  let K := G.hom z c
  have hg8 := G.inter_whiskerR β α e
  have h1 := congrArg (fun w =>
    K.vcomp (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
      (K.vcomp w (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.interInv β α) e)))) hg8
  have hL :
      K.vcomp (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
        (K.vcomp (K.vcomp (K.eqToHom₂ (G.interTgt_whiskerR β α e))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.inter β α) e)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.interInv β α) e))) =
      K.vcomp (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
        (K.eqToHom₂ (G.interTgt_whiskerR β α e)) := by
    rw [K.vcomp_assoc (K.eqToHom₂ (G.interTgt_whiskerR β α e))]
    have hc : K.vcomp (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.inter β α) e))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.interInv β α) e)) = K.id₂ _ := by
      rw [← K.whiskerL_vcomp, ← G.whiskerR₃_vcomp, G.inter_comp_inv, G.whiskerR₃_id, K.whiskerL_id]
    rw [hc, K.vcomp_id]
  have hR :
      K.vcomp (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
        (K.vcomp (K.vcomp (K.whiskerR (G.inter β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
          (K.eqToHom₂ (G.interSrc_whiskerR β α e)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.interInv β α) e))) =
      K.vcomp (K.eqToHom₂ (G.interSrc_whiskerR β α e))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ g' f' e)) (G.whiskerR₃ (G.interInv β α) e)) := by
    rw [← K.vcomp_assoc (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) _),
        ← K.vcomp_assoc (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) _)]
    have hc : K.vcomp (K.whiskerR (G.interInv β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e)))
        (K.whiskerR (G.inter β (G.whiskerR₂ α e)) (G.eqToHom₂ (G.assoc₁ g f e))) = K.id₂ _ := by
      rw [← K.whiskerR_vcomp, G.inter_inv_comp, K.whiskerR_id]
    rw [hc, K.id_vcomp]
  change _ = _ at h1
  rw [hL, hR] at h1
  exact h1.symm

/-- Inverse of **(G9)**: `Σ⁻¹_{γ ▷ g, α} ≃ Σ⁻¹_{γ, g ◁ α}`. -/
theorem interInv_whiskerMid (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    (G.hom a d).vcomp
      ((G.hom a d).eqToHom₂ (G.interSrc_whiskerMid γ g α))
      ((G.hom a d).whiskerL (G.eqToHom₂ (G.assoc₁ h' g f'))
        (G.interInv (G.whiskerR₂ γ g) α)) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR (G.interInv γ (G.whiskerL₂ g α))
        (G.eqToHom₂ (G.assoc₁ h g f)))
      ((G.hom a d).eqToHom₂ (G.interTgt_whiskerMid γ g α)) := by
  let K := G.hom a d
  have hg9 := G.inter_whiskerMid γ g α
  have h1 := congrArg (fun w =>
    K.vcomp (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
      (K.vcomp w (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.interInv (G.whiskerR₂ γ g) α)))) hg9
  have hL :
      K.vcomp (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.vcomp (K.vcomp (K.eqToHom₂ (G.interTgt_whiskerMid γ g α))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.inter (G.whiskerR₂ γ g) α)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.interInv (G.whiskerR₂ γ g) α))) =
      K.vcomp (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.eqToHom₂ (G.interTgt_whiskerMid γ g α)) := by
    rw [K.vcomp_assoc (K.eqToHom₂ (G.interTgt_whiskerMid γ g α))]
    have hc : K.vcomp (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.inter (G.whiskerR₂ γ g) α))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.interInv (G.whiskerR₂ γ g) α)) = K.id₂ _ := by
      rw [← K.whiskerL_vcomp, G.inter_comp_inv, K.whiskerL_id]
    rw [hc, K.vcomp_id]
  have hR :
      K.vcomp (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.vcomp (K.vcomp (K.whiskerR (G.inter γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
          (K.eqToHom₂ (G.interSrc_whiskerMid γ g α)))
          (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.interInv (G.whiskerR₂ γ g) α))) =
      K.vcomp (K.eqToHom₂ (G.interSrc_whiskerMid γ g α))
        (K.whiskerL (G.eqToHom₂ (G.assoc₁ h' g f')) (G.interInv (G.whiskerR₂ γ g) α)) := by
    rw [← K.vcomp_assoc (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) _),
        ← K.vcomp_assoc (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) _)]
    have hc : K.vcomp (K.whiskerR (G.interInv γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f)))
        (K.whiskerR (G.inter γ (G.whiskerL₂ g α)) (G.eqToHom₂ (G.assoc₁ h g f))) = K.id₂ _ := by
      rw [← K.whiskerR_vcomp, G.inter_inv_comp, K.whiskerR_id]
    rw [hc, K.id_vcomp]
  change _ = _ at h1
  rw [hL, hR] at h1
  exact h1.symm

/-! ## 5. Structural Pseudonatural Adjoint Equivalences (`leftUnitor`, `rightUnitor`) -/

/-- Left unitor pseudonatural adjoint equivalence `l : I_b ⊗ (-) ≃ Id` for `GrayCategory G`. -/
def leftUnitorEquiv (G : GrayCategory) (a b : G.Obj) :
    PseudonaturalAdjointEquiv
      ((G.compPseudofunctor a b b).comp
        (((G.unitPseudofunctor b).prod (Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom a b)))).comp
          (Pseudofunctor.leftUnitInsert (Bicategory.ofStrict2Cat (G.hom a b)))))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom a b))) :=
  mkStrictPseudonaturalAdjointEquiv
    (p := fun f => G.id_comp₁ f)
    (homEq := fun {f f'} α => by
      change (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ (G.id_comp₁ f'))
               (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) =
             (G.hom a b).comp₁ α ((G.hom a b).eqToHom₁ (G.id_comp₁ f))
      rw [G.interSrc_id_left, G.id_whiskerL₂])
    (to_nat_naturality := fun {f f'} {α₁ α₂} Φ => by
      change (G.hom a b).vcomp ((G.hom a b).hcomp Φ ((G.hom a b).id₂ _)) ((G.hom a b).eqToHom₂ _) =
             (G.hom a b).vcomp ((G.hom a b).eqToHom₂ _)
               ((G.hom a b).hcomp ((G.hom a b).id₂ _)
                 ((G.hom a b).hcomp (G.whiskerR₃ ((G.hom b b).id₂ _) f') (G.whiskerL₃ (G.id₁ b) Φ)))
      have h1 : (G.hom a b).hcomp (G.whiskerR₃ ((G.hom b b).id₂ ((G.hom b b).id₁ (G.id₁ b))) f')
                  (G.whiskerL₃ (G.id₁ b) Φ) =
                (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (G.interSrc_id_left (G.id₁ b) α₂).symm)
                  ((G.hom a b).vcomp (G.whiskerL₃ (G.id₁ b) Φ)
                    ((G.hom a b).eqToHom₂ (G.interSrc_id_left (G.id₁ b) α₁))) := by
        rw [G.whiskerR₃_id]
        have h2 := (G.hom a b).hcomp_eqToHom₂_left_comm (G.whiskerR₂_id (G.id₁ b) f') (G.whiskerL₃ (G.id₁ b) Φ)
        have h3 := (G.hom a b).id_hcomp (G.whiskerL₃ (G.id₁ b) Φ)
        have h5 : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (G.interSrc_id_left (G.id₁ b) α₂).symm)
            ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ (G.whiskerL₂ (G.id₁ b) α₂)))
              ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg (fun x => (G.hom a b).comp₁ x (G.whiskerL₂ (G.id₁ b) α₂)) (G.whiskerR₂_id (G.id₁ b) f')))
                ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f')) (G.whiskerL₃ (G.id₁ b) Φ)))) =
          (G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f')) (G.whiskerL₃ (G.id₁ b) Φ) := by
          simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
          rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp]
        rw [← h5]; congr 1
        rw [h2, ← (G.hom a b).vcomp_assoc, h3, (G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_eq]
      rw [h1, Strict2Cat.hL_vcomp, Strict2Cat.hL_vcomp,
          Strict2Cat.whiskerL_eqToHom₂, Strict2Cat.whiskerL_eqToHom₂]
      simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
      have hid := G.id_whiskerL₃ Φ
      unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at hid
      rw [Strict2Cat.eqToHom₂_split _ (G.id_whiskerL₂ α₂), (G.hom a b).vcomp_assoc,
          ← (G.hom a b).vcomp_assoc ((G.hom a b).eqToHom₂ (G.id_whiskerL₂ α₂)), hid]
      simp only [(G.hom a b).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
      rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp])
    (to_nat_id := fun f => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
          (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _))
      · exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom b b).isEqToHom₂_id₂ _) ((G.hom b b).isEqToHom₂_id₂ _)) _)
                (G.isEqToHom₂_whiskerL₃ _ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))))
              ((G.hom a b).isEqToHom₂_eqToHom₂ _))))
    (to_nat_comp := fun {f₁ f₂ f₃} β α => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom b b).isEqToHom₂_id₂ _) ((G.hom b b).isEqToHom₂_eqToHom₂ _)) _)
                (G.isEqToHom₂_whiskerL₃ _ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))))
              (by
                dsimp only [compPseudofunctor]
                unfold compMapCompHom
                rw [G.interInv_id_left (G.id₁ b) β]
                exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
                  (Strict2Cat.IsEqToHom₂.vcomp
                    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
                      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _)))
                    ((G.hom a b).isEqToHom₂_eqToHom₂ _)))))
      · exact Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
          (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp
                  (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
                  ((G.hom a b).isEqToHom₂_eqToHom₂ _))))))

/-- Right unitor pseudonatural adjoint equivalence `r : (-) ⊗ I_a ≃ Id` for `GrayCategory G`. -/
def rightUnitorEquiv (G : GrayCategory) (a b : G.Obj) :
    PseudonaturalAdjointEquiv
      ((G.compPseudofunctor a a b).comp
        (((Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom a b))).prod (G.unitPseudofunctor a)).comp
          (Pseudofunctor.rightUnitInsert (Bicategory.ofStrict2Cat (G.hom a b)))))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom a b))) :=
  mkStrictPseudonaturalAdjointEquiv
    (p := fun f => G.comp₁_id f)
    (homEq := fun {f f'} α => by
      change (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ (G.comp₁_id f'))
               (G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) =
             (G.hom a b).comp₁ α ((G.hom a b).eqToHom₁ (G.comp₁_id f))
      rw [G.interSrc_id_right, G.whiskerR_id₂])
    (to_nat_naturality := fun {f f'} {α₁ α₂} Φ => by
      change (G.hom a b).vcomp ((G.hom a b).hcomp Φ ((G.hom a b).id₂ _)) ((G.hom a b).eqToHom₂ _) =
             (G.hom a b).vcomp ((G.hom a b).eqToHom₂ _)
               ((G.hom a b).hcomp ((G.hom a b).id₂ _)
                 ((G.hom a b).hcomp (G.whiskerR₃ Φ (G.id₁ a)) (G.whiskerL₃ f ((G.hom a a).id₂ _))))
      have h1 : (G.hom a b).hcomp (G.whiskerR₃ Φ (G.id₁ a))
                  (G.whiskerL₃ f ((G.hom a a).id₂ ((G.hom a a).id₁ (G.id₁ a)))) =
                (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (G.interSrc_id_right α₂ (G.id₁ a)).symm)
                  ((G.hom a b).vcomp (G.whiskerR₃ Φ (G.id₁ a))
                    ((G.hom a b).eqToHom₂ (G.interSrc_id_right α₁ (G.id₁ a)))) := by
        rw [G.whiskerL₃_id]
        have h2 := (G.hom a b).hcomp_eqToHom₂_right_comm (G.whiskerR₃ Φ (G.id₁ a)) (G.whiskerL₂_id f (G.id₁ a))
        have h3 := (G.hom a b).hcomp_id_right (G.whiskerR₃ Φ (G.id₁ a))
        have h5 : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (G.interSrc_id_right α₂ (G.id₁ a)).symm)
            ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((G.hom a b).comp₁_id (G.whiskerR₂ α₂ (G.id₁ a))))
              ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ (G.whiskerR₂ α₂ (G.id₁ a))) (G.whiskerL₂_id f (G.id₁ a))))
                ((G.hom a b).hcomp (G.whiskerR₃ Φ (G.id₁ a)) ((G.hom a b).id₂ (G.whiskerL₂ f ((G.hom a a).id₁ (G.id₁ a))))))) =
          (G.hom a b).hcomp (G.whiskerR₃ Φ (G.id₁ a)) ((G.hom a b).id₂ (G.whiskerL₂ f ((G.hom a a).id₁ (G.id₁ a)))) := by
          simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
          rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp]
        rw [← h5]; congr 1
        rw [h2, ← (G.hom a b).vcomp_assoc, h3, (G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_eq]
      rw [h1, Strict2Cat.hL_vcomp, Strict2Cat.hL_vcomp,
          Strict2Cat.whiskerL_eqToHom₂, Strict2Cat.whiskerL_eqToHom₂]
      simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
      have hid := G.whiskerR_id₃ Φ
      unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at hid
      rw [Strict2Cat.eqToHom₂_split _ (G.whiskerR_id₂ α₂), (G.hom a b).vcomp_assoc,
          ← (G.hom a b).vcomp_assoc ((G.hom a b).eqToHom₂ (G.whiskerR_id₂ α₂)), hid]
      simp only [(G.hom a b).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
      rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp])
    (to_nat_id := fun f => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
          (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _))
      · exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _)) _)
                (G.isEqToHom₂_whiskerL₃ _ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a a).isEqToHom₂_id₂ _) ((G.hom a a).isEqToHom₂_id₂ _))))
              ((G.hom a b).isEqToHom₂_eqToHom₂ _))))
    (to_nat_comp := fun {f₁ f₂ f₃} β α => by
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _)) _)
                (G.isEqToHom₂_whiskerL₃ _ (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a a).isEqToHom₂_id₂ _) ((G.hom a a).isEqToHom₂_eqToHom₂ _))))
              (by
                dsimp only [compPseudofunctor]
                unfold compMapCompHom
                rw [G.interInv_id_right α (G.id₁ a)]
                exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
                  (Strict2Cat.IsEqToHom₂.vcomp
                    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
                      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _)))
                    ((G.hom a b).isEqToHom₂_eqToHom₂ _)))))
      · exact Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
          (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _))
              (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp
                  (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _))
                  ((G.hom a b).isEqToHom₂_eqToHom₂ _))))))

/-! ## 6. Associator Pseudonatural Adjoint Equivalence (`assocEquiv`) -/

/-- Auxiliary 2-cell associativity naturality equation for `assocEquiv`:
`eqToHom₁ (assoc₁ h' g' f') •₂ ((γ ▷ g' •₂ h ◁ β) ▷ f' •₂ (h • g) ◁ α)
  = (γ ▷ (g' • f') •₂ h ◁ (β ▷ f' •₂ g ◁ α)) •₂ eqToHom₁ (assoc₁ h g f)`. -/
theorem assoc_homEq (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (γ : G.Hom₂ h h') (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g' f'))
      (G.interSrc (G.interSrc γ β) α) =
    (G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α))
      ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
  let K := G.hom a d
  unfold GrayCore.interSrc
  rw [G.whiskerR₂_comp, G.whiskerL₂_comp]
  calc
    K.comp₁ (K.eqToHom₁ (G.assoc₁ h' g' f'))
        (K.comp₁ (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ g') f') (G.whiskerR₂ (G.whiskerL₂ h β) f'))
          (G.whiskerL₂ (G.comp₁ h g) α))
      = K.comp₁ (K.comp₁ (K.eqToHom₁ (G.assoc₁ h' g' f')) (G.whiskerR₂ (G.whiskerR₂ γ g') f'))
          (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β) f') (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [K.assoc₁, ← K.assoc₁ (K.eqToHom₁ (G.assoc₁ h' g' f'))]
    _ = K.comp₁ (K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f')) (K.eqToHom₁ (G.assoc₁ h g' f')))
          (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β) f') (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [G.whiskerR_comp₂]
    _ = K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f'))
          (K.comp₁ (K.comp₁ (K.eqToHom₁ (G.assoc₁ h g' f')) (G.whiskerR₂ (G.whiskerL₂ h β) f'))
            (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [K.assoc₁, ← K.assoc₁ (K.eqToHom₁ (G.assoc₁ h g' f'))]
    _ = K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f'))
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f')) (K.eqToHom₁ (G.assoc₁ h g f')))
            (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [G.whisker_mid₂]
    _ = K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f'))
          (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f'))
            (K.comp₁ (K.eqToHom₁ (G.assoc₁ h g f')) (G.whiskerL₂ (G.comp₁ h g) α))) := by
          rw [K.assoc₁]
    _ = K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f'))
          (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f'))
            (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α)) (K.eqToHom₁ (G.assoc₁ h g f)))) := by
          rw [G.comp_whiskerL₂]
    _ = K.comp₁ (K.comp₁ (G.whiskerR₂ γ (G.comp₁ g' f'))
          (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f')) (G.whiskerL₂ h (G.whiskerL₂ g α))))
          (K.eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← K.assoc₁ (G.whiskerL₂ h (G.whiskerR₂ β f')), ← K.assoc₁]

private theorem assoc_nat_naturality (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {γ₁ γ₂ : G.Hom₂ h h'} {β₁ β₂ : G.Hom₂ g g'} {α₁ α₂ : G.Hom₂ f f'}
    (Θ : G.Hom₃ γ₁ γ₂) (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    (G.hom a d).vcomp
      ((G.hom a d).hcomp
        ((G.hom a d).hcomp (G.whiskerR₃ Θ (G.comp₁ g' f'))
          (G.whiskerL₃ h ((G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ))))
        ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))))
      ((G.hom a d).eqToHom₂ (G.assoc_homEq γ₁ β₁ α₁)) =
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.assoc_homEq γ₂ β₂ α₂))
      ((G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g' f')))
        ((G.hom a d).hcomp
          (G.whiskerR₃ ((G.hom b d).hcomp (G.whiskerR₃ Θ g') (G.whiskerL₃ h Ψ)) f')
          (G.whiskerL₃ (G.comp₁ h g) Φ))) := by
  let K := G.hom a d
  let W₁L := G.whiskerR₃ (G.whiskerR₃ Θ g') f'
  let W₂L := G.whiskerR₃ (G.whiskerL₃ h Ψ) f'
  let W₃L := G.whiskerL₃ (G.comp₁ h g) Φ
  let W₁R := G.whiskerR₃ Θ (G.comp₁ g' f')
  let W₂R := G.whiskerL₃ h (G.whiskerR₃ Ψ f')
  let W₃R := G.whiskerL₃ h (G.whiskerL₃ g Φ)
  let e0 := K.eqToHom₁ (G.assoc₁ h g f)
  let e1 := K.eqToHom₁ (G.assoc₁ h g f')
  let e2 := K.eqToHom₁ (G.assoc₁ h g' f')
  let e3 := K.eqToHom₁ (G.assoc₁ h' g' f')
  have hLexp : G.whiskerL₃ h ((G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ)) =
      K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp h (G.whiskerR₂ β₂ f') (G.whiskerL₂ g α₂)).symm)
        (K.vcomp (K.hcomp W₂R W₃R)
          (K.eqToHom₂ (G.whiskerL₂_comp h (G.whiskerR₂ β₁ f') (G.whiskerL₂ g α₁)))) := by
    have h1 := G.whiskerL₃_hcomp h (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ)
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp h (G.whiskerR₂ β₂ f') (G.whiskerL₂ g α₂)).symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  have hRexp : G.whiskerR₃ ((G.hom b d).hcomp (G.whiskerR₃ Θ g') (G.whiskerL₃ h Ψ)) f' =
      K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp (G.whiskerR₂ γ₂ g') (G.whiskerL₂ h β₂) f').symm)
        (K.vcomp (K.hcomp W₁L W₂L)
          (K.eqToHom₂ (G.whiskerR₂_comp (G.whiskerR₂ γ₁ g') (G.whiskerL₂ h β₁) f'))) := by
    have h1 := G.whiskerR₃_hcomp (G.whiskerR₃ Θ g') (G.whiskerL₃ h Ψ) f'
    have h2 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp (G.whiskerR₂ γ₂ g') (G.whiskerL₂ h β₂) f').symm)) h1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
    exact h2
  have step1 :
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₂ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂)))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁]))
        (K.hcomp (K.id₂ e3) (K.hcomp W₁L (K.hcomp W₂L W₃L))) =
      K.vcomp (K.hcomp W₁R (K.hcomp (K.id₂ e2) (K.hcomp W₂L W₃L)))
        (K.eqToHom₂ (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₁ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₁) f') (G.whiskerL₂ (G.comp₁ h g) α₁))) =
            K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₁) f') (G.whiskerL₂ (G.comp₁ h g) α₁)))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁])) := by
    have s1 := G.whiskerR_comp₃ Θ g' f'
    unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at s1
    have ha := K.hcomp_assoc_inv_eq (K.id₂ e3) W₁L (K.hcomp W₂L W₃L)
    have hb := K.hcomp_assoc_eq W₁R (K.id₂ e2) (K.hcomp W₂L W₃L)
    have hc : K.vcomp (K.hcomp (K.eqToHom₂ (G.whiskerR_comp₂ γ₂ g' f')) (K.id₂ _))
        (K.hcomp (K.hcomp (K.id₂ e3) W₁L) (K.hcomp W₂L W₃L)) =
      K.vcomp (K.hcomp (K.hcomp W₁R (K.id₂ e2)) (K.hcomp W₂L W₃L))
        (K.hcomp (K.eqToHom₂ (G.whiskerR_comp₂ γ₁ g' f')) (K.id₂ _)) := by
      rw [K.interchange, K.id_vcomp, K.interchange, K.vcomp_id, s1]
    rw [K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂] at hc
    rw [K.eqToHom₂_split (K.assoc₁ e3 (G.whiskerR₂ (G.whiskerR₂ γ₂ g') f') _).symm, K.vcomp_assoc, ha]
    rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) (G.whiskerR_comp₂ γ₂ g' f')),
        K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) (G.whiskerR_comp₂ γ₂ g' f'))), hc]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.hcomp W₁R (K.id₂ e2)) _), hb]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_eq]
  have step2_inner :
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂)) =
            K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₂))
          rw [← K.assoc₁, G.whisker_mid₂, K.assoc₁]))
        (K.hcomp (K.id₂ e2) (K.hcomp W₂L W₃L)) =
      K.vcomp (K.hcomp W₂R (K.hcomp (K.id₂ e1) W₃L))
        (K.eqToHom₂ (by
          change K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₁) f') (G.whiskerL₂ (G.comp₁ h g) α₁)) =
            K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₁))
          rw [← K.assoc₁, G.whisker_mid₂, K.assoc₁])) := by
    have s2 := G.whisker_mid₃ h Ψ f'
    unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at s2
    have ha := K.hcomp_assoc_inv_eq (K.id₂ e2) W₂L W₃L
    have hb := K.hcomp_assoc_eq W₂R (K.id₂ e1) W₃L
    have hc : K.vcomp (K.hcomp (K.eqToHom₂ (G.whisker_mid₂ h β₂ f')) (K.id₂ _))
        (K.hcomp (K.hcomp (K.id₂ e2) W₂L) W₃L) =
      K.vcomp (K.hcomp (K.hcomp W₂R (K.id₂ e1)) W₃L)
        (K.hcomp (K.eqToHom₂ (G.whisker_mid₂ h β₁ f')) (K.id₂ _)) := by
      rw [K.interchange, K.id_vcomp, K.interchange, K.vcomp_id, s2]
    rw [K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂] at hc
    rw [K.eqToHom₂_split (K.assoc₁ e2 (G.whiskerR₂ (G.whiskerL₂ h β₂) f') _).symm, K.vcomp_assoc, ha]
    rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) (G.whisker_mid₂ h β₂ f')),
        K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) (G.whisker_mid₂ h β₂ f'))), hc]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.hcomp W₂R (K.id₂ e1)) _), hb]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_eq]
  have step2 :
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₂)))
          rw [← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁]))
        (K.hcomp W₁R (K.hcomp (K.id₂ e2) (K.hcomp W₂L W₃L))) =
      K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp (K.id₂ e1) W₃L)))
        (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₁) f') (G.whiskerL₂ (G.comp₁ h g) α₁))) =
            K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₁)))
          rw [← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁])) := by
    have h_eq := congrArg (K.hcomp W₁R) step2_inner
    conv at h_eq =>
      lhs
      rw [← K.id_vcomp W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
    conv at h_eq =>
      rhs
      rw [← K.vcomp_id W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
    exact h_eq
  have step3 :
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₂)) e0))
          rw [G.comp_whiskerL₂]))
        (K.hcomp W₁R (K.hcomp W₂R (K.hcomp (K.id₂ e1) W₃L))) =
      K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp W₃R (K.id₂ e0))))
        (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₁))) =
            K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₁)) e0))
          rw [G.comp_whiskerL₂])) := by
    have s3 := G.comp_whiskerL₃ h g Φ
    unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at s3
    have h_eq := congrArg (fun z => K.hcomp W₁R (K.hcomp W₂R z)) s3
    have hL : K.hcomp W₁R (K.hcomp W₂R (K.vcomp (K.eqToHom₂ (G.comp_whiskerL₂ h g α₂)) (K.hcomp (K.id₂ e1) W₃L))) =
        K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ γ₂ (G.comp₁ g' f')))
            (K.hcomp (K.id₂ (G.whiskerL₂ h (G.whiskerR₂ β₂ f'))) (K.eqToHom₂ (G.comp_whiskerL₂ h g α₂))))
          (K.hcomp W₁R (K.hcomp W₂R (K.hcomp (K.id₂ e1) W₃L))) := by
      rw [K.interchange, K.id_vcomp, K.interchange, K.id_vcomp]
    have hR : K.hcomp W₁R (K.hcomp W₂R (K.vcomp (K.hcomp W₃R (K.id₂ e0)) (K.eqToHom₂ (G.comp_whiskerL₂ h g α₁)))) =
        K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp W₃R (K.id₂ e0))))
          (K.hcomp (K.id₂ (G.whiskerR₂ γ₁ (G.comp₁ g' f')))
            (K.hcomp (K.id₂ (G.whiskerL₂ h (G.whiskerR₂ β₁ f'))) (K.eqToHom₂ (G.comp_whiskerL₂ h g α₁)))) := by
      rw [K.interchange, K.vcomp_id, K.interchange, K.vcomp_id]
    rw [hL, hR, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at h_eq
    exact h_eq
  have hslide :
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₂ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₂)) e0))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁, ← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁, G.comp_whiskerL₂]))
        (K.hcomp (K.id₂ e3) (K.hcomp W₁L (K.hcomp W₂L W₃L))) =
      K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp W₃R (K.id₂ e0))))
        (K.eqToHom₂ (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₁ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₁) f') (G.whiskerL₂ (G.comp₁ h g) α₁))) =
            K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₁)) e0))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁, ← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁, G.comp_whiskerL₂])) := by
    rw [K.eqToHom₂_split (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₂ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂)))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁]), K.vcomp_assoc, step1]
    rw [K.eqToHom₂_split (by
          change K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ e2 (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ e1 (G.whiskerL₂ (G.comp₁ h g) α₂)))
          rw [← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁]),
        K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp W₁R _), step2]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.eqToHom₂ _), step3]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_eq]
  have hLHS :
      K.vcomp (K.hcomp (K.hcomp W₁R (G.whiskerL₃ h ((G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ)))) (K.id₂ e0))
        (K.eqToHom₂ (G.assoc_homEq γ₁ β₁ α₁)) =
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₂)) e0)) =
            K.comp₁ (G.interSrc γ₂ (G.interSrc β₂ α₂)) e0
          unfold GrayCore.interSrc; rw [G.whiskerL₂_comp, ← K.assoc₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')), ← K.assoc₁]))
        (K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp W₃R (K.id₂ e0))))
          (K.eqToHom₂ (by
            change K.comp₁ e3 (G.interSrc (G.interSrc γ₁ β₁) α₁) =
              K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
                (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₁)) e0))
            rw [G.assoc_homEq]; unfold GrayCore.interSrc; rw [G.whiskerL₂_comp, K.assoc₁, K.assoc₁]))) := by
    have hL1 := congrArg (K.hcomp W₁R) hLexp
    conv at hL1 =>
      rhs
      rw [← K.id_vcomp W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
      tactic => rw [← K.vcomp_id W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
    rw [hL1, K.hR_vcomp, K.hR_vcomp, K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂]
    simp only [K.vcomp_assoc]
    have ha1 := K.hcomp_assoc_eq W₁R (K.hcomp W₂R W₃R) (K.id₂ e0)
    have ha1_inv := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f')) _ e0).symm)) ha1
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at ha1_inv
    have ha2 := congrArg (K.hcomp W₁R) (K.hcomp_assoc_eq W₂R W₃R (K.id₂ e0))
    conv at ha2 =>
      lhs; rw [← K.id_vcomp W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
    conv at ha2 =>
      rhs; rw [← K.vcomp_id W₁R, ← K.interchange, K.whiskerL_eqToHom₂]
    rw [ha1_inv]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_assoc]
    rw [K.eqToHom₂_split (congrArg (K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))) (K.assoc₁ _ _ e0)),
        K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))) (K.assoc₁ _ _ e0))), ha2]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_eq]
  have hRHS :
      K.vcomp (K.eqToHom₂ (G.assoc_homEq γ₂ β₂ α₂))
        (K.hcomp (K.id₂ e3) (K.hcomp (G.whiskerR₃ ((G.hom b d).hcomp (G.whiskerR₃ Θ g') (G.whiskerL₃ h Ψ)) f') W₃L)) =
      K.vcomp (K.eqToHom₂ (by
          change K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₂)) e0)) =
            K.comp₁ (G.interSrc γ₂ (G.interSrc β₂ α₂)) e0
          unfold GrayCore.interSrc; rw [G.whiskerL₂_comp, ← K.assoc₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')), ← K.assoc₁]))
        (K.vcomp (K.hcomp W₁R (K.hcomp W₂R (K.hcomp W₃R (K.id₂ e0))))
          (K.eqToHom₂ (by
            change K.comp₁ e3 (G.interSrc (G.interSrc γ₁ β₁) α₁) =
              K.comp₁ (G.whiskerR₂ γ₁ (G.comp₁ g' f'))
                (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₁ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₁)) e0))
            rw [G.assoc_homEq]; unfold GrayCore.interSrc; rw [G.whiskerL₂_comp, K.assoc₁, K.assoc₁]))) := by
    have hR1 := congrArg (fun z => K.hcomp z W₃L) hRexp
    conv at hR1 =>
      rhs
      rw [← K.id_vcomp W₃L, ← K.interchange, K.whiskerR_eqToHom₂]
      tactic => rw [← K.vcomp_id W₃L, ← K.interchange, K.whiskerR_eqToHom₂]
    rw [hR1, K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂]
    have ha := congrArg (K.hcomp (K.id₂ e3)) (K.hcomp_assoc_eq W₁L W₂L W₃L)
    rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at ha
    simp only [K.vcomp_eqToHom₂_assoc]
    rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _)), K.vcomp_assoc,
        ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _))), ha]
    simp only [K.vcomp_assoc]
    rw [K.eqToHom₂_split (by
          change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₂ g') f')
            (K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h β₂) f') (G.whiskerL₂ (G.comp₁ h g) α₂))) =
            K.comp₁ (G.whiskerR₂ γ₂ (G.comp₁ g' f'))
              (K.comp₁ (G.whiskerL₂ h (G.whiskerR₂ β₂ f')) (K.comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α₂)) e0))
          rw [← K.assoc₁, G.whiskerR_comp₂, K.assoc₁, ← K.assoc₁ e2, G.whisker_mid₂, K.assoc₁, G.comp_whiskerL₂]),
        K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ e3) _), hslide]
    simp only [K.vcomp_assoc, K.vcomp_eqToHom₂_eq]
  rw [hLHS, hRHS]

/-- Canonical unwrapped inner-left interchanger `h₁ ◁₃ Σ⁻¹_{β₁, α₂}` in `(G.hom a d)`. -/
private abbrev assocIbaRaw (G : GrayCategory) {a b c d : G.Obj}
    (h₁ : G.Hom₁ c d) {g₁ g₂ : G.Hom₁ b c} {f₂ f₃ : G.Hom₁ a b}
    (β₁ : G.Hom₂ g₁ g₂) (α₂ : G.Hom₂ f₂ f₃) :
    (G.hom a d).Hom2
      ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
      ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂))) :=
  (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whiskerL₂_comp h₁ (G.whiskerR₂ β₁ f₃) (G.whiskerL₂ g₁ α₂)))
    ((G.hom a d).vcomp (G.whiskerL₃ h₁ (G.interInv β₁ α₂))
      ((G.hom a d).eqToHom₂ (G.whiskerL₂_comp h₁ (G.whiskerL₂ g₂ α₂) (G.whiskerR₂ β₁ f₂)).symm))

/-- Canonical combined top-two interchanger `Σ⁻¹_{γ₁, β₂ ▷ f₃} ⋆ (h₁ ◁₃ Σ⁻¹_{β₁, α₂})`. -/
private abbrev assocMcomb (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :=
  (G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)))
    ((G.hom a d).hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃))
      ((G.hom a d).hcomp (G.assocIbaRaw h₁ β₁ α₂)
        ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)))
          ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₁))))))

/-- Canonical bottom interchanger `Σ⁻¹_{γ₁, g₂ ◁ α₂}` in `(G.hom a d)`. -/
private abbrev assocMga (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :=
  (G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)))
    ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)))
      ((G.hom a d).hcomp (G.interInv γ₁ (G.whiskerL₂ g₂ α₂))
        ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
          ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)))
            ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₁)))))))

private theorem assoc_rhs_ba (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ (K.comp₁ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃))
        (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.whiskerR₂ β₂ f₃)
          ((G.hom a c).comp₁ (G.interSrc β₁ α₂) (G.whiskerL₂ g₁ α₁))))) e1 =
        K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
      dsimp only [K, c2, e1]; unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp]
      simp only [(G.hom a d).assoc₁]))
      (K.hcomp (K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃)))
        (G.whiskerL₃ h₁ ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β₂ f₃))
          ((G.hom a c).hcomp (G.interInv β₁ α₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α₁))))))
        (K.id₂ e1)) =
    K.vcomp
      (K.hcomp (K.id₂ c2) (K.hcomp (K.id₂ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃)))
        (K.hcomp (G.assocIbaRaw h₁ β₁ α₂) (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1)))))
      (K.eqToHom₂ (by
        change K.comp₁ (K.comp₁ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃))
          (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.whiskerR₂ β₂ f₃)
            ((G.hom a c).comp₁ (G.interTgt β₁ α₂) (G.whiskerL₂ g₁ α₁))))) e1 =
          K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1]; unfold GrayCore.interSrc GrayCore.interTgt
        rw [G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp]
        simp only [(G.hom a d).assoc₁])) := by
  intro K c2 e1
  let I_ba_raw := G.assocIbaRaw h₁ β₁ α₂
  have hw1 := G.whiskerL₃_hcomp h₁ ((G.hom a c).id₂ (G.whiskerR₂ β₂ f₃))
    ((G.hom a c).hcomp (G.interInv β₁ α₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α₁)))
  have hw2 := G.whiskerL₃_hcomp h₁ (G.interInv β₁ α₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α₁))
  rw [G.whiskerL₃_id] at hw1 hw2
  have h1 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp h₁ _ _).symm)) hw1
  rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
  have h2 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp h₁ _ _).symm)) hw2
  rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
  have hba_eq : G.whiskerL₃ h₁ (G.interInv β₁ α₂) =
      K.vcomp (K.eqToHom₂ (G.whiskerL₂_comp h₁ (G.whiskerR₂ β₁ f₃) (G.whiskerL₂ g₁ α₂)).symm)
        (K.vcomp I_ba_raw (K.eqToHom₂ (G.whiskerL₂_comp h₁ (G.whiskerL₂ g₂ α₂) (G.whiskerR₂ β₁ f₂)))) := by
    dsimp only [K, I_ba_raw, assocIbaRaw]
    simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc, (G.hom a d).vcomp_eqToHom₂_eq,
               (G.hom a d).eqToHom₂_rfl, (G.hom a d).id_vcomp, (G.hom a d).vcomp_id]
  rw [h1, h2, hba_eq]
  dsimp only [K]
  simp only [(G.hom a d).hL_vcomp, (G.hom a d).hR_vcomp, (G.hom a d).whiskerL_eqToHom₂, (G.hom a d).whiskerR_eqToHom₂,
             (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  have hr1 := K.hcomp_assoc_eq (K.id₂ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃)))
    (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃)))
      (K.hcomp I_ba_raw (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))))) (K.id₂ e1)
  have hr2 := congrArg (K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃))))
    (K.hcomp_assoc_eq (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃)))
      (K.hcomp I_ba_raw (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)))) (K.id₂ e1))
  have hr3 := congrArg (fun z => K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃)))
      (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃))) z))
    (K.hcomp_assoc_eq I_ba_raw (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr2
  rw [K.hL_vcomp, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr3
  have hr4 := K.hcomp_eqToHom₂_left_comm (G.whiskerR₂_comp γ₂ γ₁ (G.comp₁ g₃ f₃))
    (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃)))
      (K.hcomp I_ba_raw (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1))))
  have hr5 := K.hcomp_assoc_eq (K.id₂ c2) (K.id₂ (G.whiskerR₂ γ₁ (G.comp₁ g₃ f₃)))
    (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃)))
      (K.hcomp I_ba_raw (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1))))
  rw [K.hcomp_id] at hr5
  have hr6 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_inv_eq (K.id₂ (G.whiskerR₂ γ₁ (G.comp₁ g₃ f₃)))
      (K.id₂ (G.whiskerL₂ h₁ (G.whiskerR₂ β₂ f₃)))
      (K.hcomp I_ba_raw (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1))))
  rw [K.hcomp_id (G.whiskerR₂ γ₁ (G.comp₁ g₃ f₃)), K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr6
  rw [K.eqToHom₂_split (K.assoc₁ _ _ e1), K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ _ _ e1)), hr1]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ _) (K.assoc₁ _ _ e1)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ _) (K.assoc₁ _ _ e1))), hr2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ _) (congrArg (K.comp₁ _) (K.assoc₁ _ _ e1))), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ _) (congrArg (K.comp₁ _) (K.assoc₁ _ _ e1)))), hr3]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) (G.whiskerR₂_comp γ₂ γ₁ (G.comp₁ g₃ f₃))), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) (G.whiskerR₂_comp γ₂ γ₁ (G.comp₁ g₃ f₃)))), hr4]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ c2 _ _), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ c2 _ _)), hr5]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ c2) _), hr6]
  dsimp only [K, c2, e1, I_ba_raw]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

private theorem assoc_rhs_gb (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ (K.comp₁ c2
        (K.comp₁ (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)))
          (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
        K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
      dsimp only [K, c2, e1]; unfold GrayCore.interSrc
      rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁]))
      (K.hcomp (K.hcomp (K.id₂ c2)
        (K.hcomp (K.whiskerR (G.interInv γ₁ (G.whiskerR₂ β₂ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)))
          (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))))) (K.id₂ e1)) =
    K.vcomp
      (K.hcomp (K.id₂ c2) (K.hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃))
        (K.hcomp (K.id₂ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))))
          (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1)))))
      (K.eqToHom₂ (by
        change K.comp₁ (K.comp₁ c2
          (K.comp₁ (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)))
            (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
          K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1]; unfold GrayCore.interSrc
        rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁])) := by
  intro K c2 e1
  let I_gb := G.interInv γ₁ (G.whiskerR₂ β₂ f₃)
  unfold Strict2Cat.whiskerR Strict2CatCore.whiskerR
  have ha1 := K.hcomp_assoc_eq (K.id₂ c2)
    (K.hcomp (K.hcomp I_gb (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂))))
      (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) (K.id₂ e1)
  have ha2 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_eq (K.hcomp I_gb (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂))))
      (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))) (K.id₂ e1))
  have ha3 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_eq I_gb (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)))
      (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))) (K.id₂ e1)))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at ha2 ha3
  have htail : K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (K.comp₁ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)) e1) =
      K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
        (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1) := by
    dsimp only [K, e1]; unfold GrayCore.interSrc
    rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁]
  have ha4 := congrArg (K.hcomp (K.id₂ c2)) (K.hcomp_eqToHom₂_right_comm I_gb htail)
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂,
      ← K.hcomp_id, ← K.hcomp_id, ← K.hcomp_id, ← K.hcomp_id] at ha4
  rw [K.eqToHom₂_split (K.assoc₁ c2 _ e1), K.vcomp_assoc, ha1]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ _ _ e1)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ e1))), ha2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ _ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) _)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ _))), ha3]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ c2) _), ha4]
  dsimp only [K, c2, e1, I_gb]
  rw [(G.hom a d).hcomp_id (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)),
      ← (G.hom a d).hcomp_id (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

private theorem assoc_rhs_ga (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ (K.comp₁ c2
        (K.comp₁ (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)) (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂)))
          (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
        K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
      dsimp only [K, c2, e1]; unfold GrayCore.interSrc
      rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁]))
      (K.hcomp (K.hcomp (K.id₂ c2)
        (K.hcomp (K.whiskerL (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)) (G.interInv γ₁ (G.whiskerL₂ g₂ α₂)))
          (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))))) (K.id₂ e1)) =
    K.vcomp (G.assocMga γ₂ γ₁ β₂ β₁ α₂ α₁)
      (K.eqToHom₂ (by
        change K.comp₁ (K.comp₁ c2
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)) (G.interTgt γ₁ (G.whiskerL₂ g₂ α₂)))
            (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
          K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (G.interTgt γ₁ (G.whiskerL₂ g₂ α₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
        dsimp only [K, c2, e1]; unfold GrayCore.interSrc
        rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁])) := by
  intro K c2 e1
  let I_ga := G.interInv γ₁ (G.whiskerL₂ g₂ α₂)
  unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL
  have ha1 := K.hcomp_assoc_eq (K.id₂ c2)
    (K.hcomp (K.hcomp (K.id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))) I_ga)
      (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) (K.id₂ e1)
  have ha2 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_eq (K.hcomp (K.id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))) I_ga)
      (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))) (K.id₂ e1))
  have ha3 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_eq (K.id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))) I_ga
      (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁))) (K.id₂ e1)))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at ha2 ha3
  have htail : K.comp₁ (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)) e1 =
      K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)) (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1) := by
    dsimp only [K, e1]; unfold GrayCore.interSrc
    rw [G.whiskerL₂_comp, (G.hom a d).assoc₁]
  have ha4 := congrArg (fun z => K.hcomp (K.id₂ c2) (K.hcomp (K.id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))) z))
    (K.hcomp_eqToHom₂_right_comm I_ga htail)
  rw [K.hL_vcomp, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂,
      ← K.hcomp_id, ← K.hcomp_id, ← K.hcomp_id] at ha4
  rw [K.eqToHom₂_split (K.assoc₁ c2 _ e1), K.vcomp_assoc, ha1]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ _ _ e1)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ e1))), ha2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)) _ _)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ _))), ha3]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ c2) _), ha4]
  dsimp only [K, c2, e1, I_ga, assocMga]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

private theorem assoc_lhs_gb (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    let e3 := K.eqToHom₁ (G.assoc₁ h₃ g₃ f₃)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ e3 (K.comp₁
        (G.whiskerR₂ ((G.hom b d).comp₁ (G.whiskerR₂ γ₂ g₃) ((G.hom b d).comp₁ (G.interSrc γ₁ β₂) (G.whiskerL₂ h₁ β₁))) f₃)
        (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))) =
        K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
      dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerL₂_comp]
      simp only [(G.hom a d).assoc₁]
      rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
          G.comp_whiskerL₂]))
      (K.hcomp (K.id₂ e3)
        (K.hcomp (G.whiskerR₃ ((G.hom b d).hcomp ((G.hom b d).id₂ (G.whiskerR₂ γ₂ g₃))
          ((G.hom b d).hcomp (G.interInv γ₁ β₂) ((G.hom b d).id₂ (G.whiskerL₂ h₁ β₁)))) f₃)
          (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))))) =
    K.vcomp
      (K.hcomp (K.id₂ c2) (K.hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃))
        (K.hcomp (K.id₂ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂))))
          (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1)))))
      (K.eqToHom₂ (by
        change K.comp₁ e3 (K.comp₁
          (G.whiskerR₂ ((G.hom b d).comp₁ (G.whiskerR₂ γ₂ g₃) ((G.hom b d).comp₁ (G.interTgt γ₁ β₂) (G.whiskerL₂ h₁ β₁))) f₃)
          (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))) =
          K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1, e3]; unfold GrayCore.interTgt
        rw [G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerL₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂])) := by
  intro K c2 e1 e3
  let I_gb := G.interInv γ₁ (G.whiskerR₂ β₂ f₃)
  have hw1 := G.whiskerR₃_hcomp ((G.hom b d).id₂ (G.whiskerR₂ γ₂ g₃))
    ((G.hom b d).hcomp (G.interInv γ₁ β₂) ((G.hom b d).id₂ (G.whiskerL₂ h₁ β₁))) f₃
  have hw2 := G.whiskerR₃_hcomp (G.interInv γ₁ β₂) ((G.hom b d).id₂ (G.whiskerL₂ h₁ β₁)) f₃
  rw [G.whiskerR₃_id] at hw1 hw2
  have h1 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp _ _ f₃).symm)) hw1
  rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h1
  have h2 := congrArg (K.vcomp (K.eqToHom₂ (G.whiskerR₂_comp _ _ f₃).symm)) hw2
  rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_left, K.id_vcomp] at h2
  rw [h1, h2]
  dsimp only [K]
  simp only [(G.hom a d).hL_vcomp, (G.hom a d).hR_vcomp, (G.hom a d).whiskerL_eqToHom₂, (G.hom a d).whiskerR_eqToHom₂,
             (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  have hg8 := G.interInv_whiskerR γ₁ β₂ f₃
  unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at hg8
  let tailL := K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃) (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))
  let tailR := K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
    (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)
  have htail : K.comp₁ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)) tailL = tailR := by
    dsimp only [K, e1, tailL, tailR]
    rw [G.whiskerL₂_comp, ← (G.hom a d).assoc₁, G.whisker_mid₂, (G.hom a d).assoc₁,
        ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂,
        (G.hom a d).assoc₁, G.comp_whiskerL₂]
    simp only [(G.hom a d).assoc₁]
  have hg8_tail := congrArg (fun z => K.hcomp (K.id₂ c2) (K.hcomp z (K.id₂ tailL))) hg8
  rw [K.hR_vcomp, K.hR_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hg8_tail
  have hr0 := congrArg (K.hcomp (K.id₂ e3))
    (K.hcomp_assoc_eq (K.id₂ (G.whiskerR₂ (G.whiskerR₂ γ₂ g₃) f₃))
      (K.hcomp (G.whiskerR₃ (G.interInv γ₁ β₂) f₃) (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃)))
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))))
  have hr0' := congrArg (fun z => K.hcomp (K.id₂ e3) (K.hcomp (K.id₂ (G.whiskerR₂ (G.whiskerR₂ γ₂ g₃) f₃)) z))
    (K.hcomp_assoc_eq (G.whiskerR₃ (G.interInv γ₁ β₂) f₃)
      (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃))
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr0
  rw [K.hL_vcomp, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr0'
  have hr1 := K.hcomp_assoc_inv_eq (K.id₂ e3) (K.id₂ (G.whiskerR₂ (G.whiskerR₂ γ₂ g₃) f₃))
    (K.hcomp (G.whiskerR₃ (G.interInv γ₁ β₂) f₃) (K.hcomp (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃))
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁)))))
  rw [K.hcomp_id e3] at hr1
  have hr2 := K.hcomp_eqToHom₂_left_comm (G.whiskerR_comp₂ γ₂ g₃ f₃)
    (K.hcomp (G.whiskerR₃ (G.interInv γ₁ β₂) f₃) (K.hcomp (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃))
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁)))))
  have hr3 := K.hcomp_assoc_eq (K.id₂ c2) (K.id₂ (K.eqToHom₁ (G.assoc₁ h₂ g₃ f₃)))
    (K.hcomp (G.whiskerR₃ (G.interInv γ₁ β₂) f₃) (K.hcomp (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃))
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁)))))
  rw [K.hcomp_id] at hr3
  have hr4 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_inv_eq (K.id₂ (K.eqToHom₁ (G.assoc₁ h₂ g₃ f₃)))
      (G.whiskerR₃ (G.interInv γ₁ β₂) f₃) (K.id₂ tailL))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr4
  have hr5 := congrArg (K.hcomp (K.id₂ c2))
    (K.hcomp_assoc_eq I_gb (K.id₂ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃))) (K.id₂ tailL))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.hcomp_id] at hr5
  have hr6 := congrArg (K.hcomp (K.id₂ c2)) (K.hcomp_eqToHom₂_right_comm I_gb htail)
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr6
  rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _))), hr0]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (congrArg (K.comp₁ _) (K.assoc₁ _ _ _))), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ e3) (congrArg (K.comp₁ _) (K.assoc₁ _ _ _)))), hr0']
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ e3 _ _).symm, K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ e3 _ _).symm), hr1]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) (G.whiskerR_comp₂ γ₂ g₃ f₃)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) (G.whiskerR_comp₂ γ₂ g₃ f₃))), hr2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ c2 _ _), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ c2 _ _)), hr3]
  simp only [K.vcomp_assoc]
  rw [K.hcomp_id (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₃)]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ (K.eqToHom₁ (G.assoc₁ h₂ g₃ f₃)) _ tailL).symm), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ _).symm)), hr4]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (congrArg (fun x => K.comp₁ x tailL) (G.interSrc_whiskerR γ₁ β₂ f₃))),
      K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (congrArg (fun x => K.comp₁ x tailL) (G.interSrc_whiskerR γ₁ β₂ f₃)))),
      hg8_tail]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ c2) (K.assoc₁ _ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)) tailL)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ c2) (K.assoc₁ _ _ tailL))), hr5]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ c2) _), hr6]
  dsimp only [K, c2, e1, I_gb, tailR]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq, ← (G.hom a d).hcomp_id]

private theorem assoc_lhs_ba (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    let e3 := K.eqToHom₁ (G.assoc₁ h₃ g₃ f₃)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
        (K.comp₁ (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃) (G.interSrc (G.whiskerL₂ h₁ β₁) α₂))
          (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
        K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
      dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc GrayCore.interTgt
      rw [G.whiskerR₂_comp]
      simp only [(G.hom a d).assoc₁]
      rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
          G.comp_whiskerL₂]))
      (K.hcomp (K.id₂ e3)
        (K.hcomp (K.id₂ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃))
          (K.hcomp (K.whiskerL (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃) (G.interInv (G.whiskerL₂ h₁ β₁) α₂))
            (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))))) =
    K.vcomp
      (K.hcomp (K.id₂ c2) (K.hcomp (K.id₂ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃)))
        (K.hcomp (G.assocIbaRaw h₁ β₁ α₂) (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1)))))
      (K.eqToHom₂ (by
        change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
          (K.comp₁ (K.comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃) (G.interTgt (G.whiskerL₂ h₁ β₁) α₂))
            (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
          K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc GrayCore.interTgt
        rw [G.whiskerR₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₂)), G.whisker_mid₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂])) := by
  intro K c2 e1 e3
  let I_ba := G.whiskerL₃ h₁ (G.interInv β₁ α₂)
  let I_ba_raw := G.assocIbaRaw h₁ β₁ α₂
  unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL
  let headL := K.comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃) (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃)
  let headR := K.comp₁ c2 (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
  have hhead : K.comp₁ e3 headL = K.comp₁ headR (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)) := by
    dsimp only [K, c2, e3, headL, headR]; unfold GrayCore.interSrc GrayCore.interTgt
    rw [G.whiskerR₂_comp]
    simp only [(G.hom a d).assoc₁]
    rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
        ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
        G.whiskerR_comp₂]
  have hg7 := G.interInv_whiskerL h₁ β₁ α₂
  unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at hg7
  have hg7_full := congrArg (fun z => K.hcomp (K.id₂ headR) (K.hcomp z (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))) hg7
  rw [K.hR_vcomp, K.hR_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hg7_full
  have hr0 := congrArg (fun z => K.hcomp (K.id₂ e3) (K.hcomp (K.id₂ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)) z))
    (K.hcomp_assoc_eq (K.id₂ (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃)) (G.interInv (G.whiskerL₂ h₁ β₁) α₂)
      (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hL_vcomp, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr0
  have hr1' := congrArg (K.hcomp (K.id₂ e3))
    (K.hcomp_assoc_inv_eq (K.id₂ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃))
      (K.id₂ (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃))
      (K.hcomp (G.interInv (G.whiskerL₂ h₁ β₁) α₂) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))))
  rw [K.hcomp_id, K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr1'
  have hr2 := K.hcomp_assoc_inv_eq (K.id₂ e3) (K.id₂ headL)
    (K.hcomp (G.interInv (G.whiskerL₂ h₁ β₁) α₂) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hcomp_id] at hr2
  have hr3 := K.hcomp_eqToHom₂_left_comm hhead
    (K.hcomp (G.interInv (G.whiskerL₂ h₁ β₁) α₂) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  have hr4 := K.hcomp_assoc_eq (K.id₂ headR) (K.id₂ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)))
    (K.hcomp (G.interInv (G.whiskerL₂ h₁ β₁) α₂) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hcomp_id] at hr4
  have hr5 := congrArg (K.hcomp (K.id₂ headR))
    (K.hcomp_assoc_inv_eq (K.id₂ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)))
      (G.interInv (G.whiskerL₂ h₁ β₁) α₂) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr5
  have hr6 := congrArg (K.hcomp (K.id₂ headR))
    (K.hcomp_assoc_eq I_ba (K.id₂ (K.eqToHom₁ (G.assoc₁ h₁ g₁ f₂))) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.hcomp_id] at hr6
  have hr7 := congrArg (K.hcomp (K.id₂ headR)) (K.hcomp_eqToHom₂_right_comm I_ba (G.comp_whiskerL₂ h₁ g₁ α₁))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr7
  have hr8 := K.hcomp_assoc_eq (K.id₂ c2) (K.id₂ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃)))
    (K.hcomp I_ba (K.hcomp (K.id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) (K.id₂ e1)))
  rw [K.hcomp_id] at hr8
  rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (congrArg (K.comp₁ _) (K.assoc₁ _ _ _))), K.vcomp_assoc, hr0]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _).symm), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ e3) (K.assoc₁ _ _ _).symm)), hr1']
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ e3 headL _).symm, K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ e3 headL _).symm), hr2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) hhead), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) hhead)), hr3]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ headR _ _), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ headR _ _)), hr4]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (K.assoc₁ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₃)) _ _).symm), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (K.assoc₁ _ _ _).symm)), hr5]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (congrArg (fun x => K.comp₁ x _) (G.interSrc_whiskerL h₁ β₁ α₂))),
      K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (congrArg (fun x => K.comp₁ x _) (G.interSrc_whiskerL h₁ β₁ α₂)))),
      hg7_full]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (K.assoc₁ _ (K.eqToHom₁ (G.assoc₁ h₁ g₁ f₂)) _)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (K.assoc₁ _ _ _))), hr6]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (congrArg (K.comp₁ _) (G.comp_whiskerL₂ h₁ g₁ α₁))), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (congrArg (K.comp₁ _) (G.comp_whiskerL₂ h₁ g₁ α₁)))), hr7]
  simp only [K.vcomp_assoc]
  rw [← K.hcomp_id (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1]
  rw [K.eqToHom₂_split (K.assoc₁ c2 (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃)) _), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ c2 _ _)), hr8]
  dsimp only [K, c2, e1, I_ba]
  rw [(G.hom a d).hcomp_id (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))]
  simp only [(G.hom a d).hR_vcomp, (G.hom a d).hL_vcomp, (G.hom a d).whiskerR_eqToHom₂, (G.hom a d).whiskerL_eqToHom₂,
             (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

private theorem assoc_lhs_ga (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    let e3 := K.eqToHom₁ (G.assoc₁ h₃ g₃ f₃)
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
        (K.comp₁ (K.comp₁ (G.interSrc (G.whiskerR₂ γ₁ g₂) α₂) (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂))
          (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
        K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
          (K.comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
            (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
      dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp]
      simp only [(G.hom a d).assoc₁]
      rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
          ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₂)), G.whisker_mid₂, (G.hom a d).assoc₁,
          G.comp_whiskerL₂]))
      (K.hcomp (K.id₂ e3)
        (K.hcomp (K.id₂ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃))
          (K.hcomp (K.whiskerR (G.interInv (G.whiskerR₂ γ₁ g₂) α₂) (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂))
            (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))))) =
    K.vcomp (G.assocMga γ₂ γ₁ β₂ β₁ α₂ α₁)
      (K.eqToHom₂ (by
        change K.comp₁ e3 (K.comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
          (K.comp₁ (K.comp₁ (G.interTgt (G.whiskerR₂ γ₁ g₂) α₂) (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂))
            (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
          K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (G.interTgt γ₁ (G.whiskerL₂ g₂ α₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
        dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc GrayCore.interTgt
        rw [G.whiskerR₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₂)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₂)), G.whisker_mid₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂])) := by
  intro K c2 e1 e3
  let I_ga := G.interInv γ₁ (G.whiskerL₂ g₂ α₂)
  unfold Strict2Cat.whiskerR Strict2CatCore.whiskerR
  let headL := G.whiskerR₂ (G.interSrc γ₂ β₂) f₃
  let headR := K.comp₁ c2 (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
  let tailL := K.comp₁ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂) (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)
  let tailR := K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)) (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)
  have hhead : K.comp₁ e3 headL = K.comp₁ headR (K.eqToHom₁ (G.assoc₁ h₂ g₂ f₃)) := by
    dsimp only [K, c2, e3, headL, headR]; unfold GrayCore.interSrc
    rw [G.whiskerR₂_comp, ← (G.hom a d).assoc₁, G.whiskerR_comp₂, (G.hom a d).assoc₁,
        G.whisker_mid₂, ← (G.hom a d).assoc₁]
  have htail : K.comp₁ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₂)) tailL = tailR := by
    dsimp only [K, e1, tailL, tailR]
    rw [← (G.hom a d).assoc₁, G.whisker_mid₂, (G.hom a d).assoc₁, G.comp_whiskerL₂]
  have hg9 := G.interInv_whiskerMid γ₁ g₂ α₂
  unfold Strict2Cat.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerL Strict2CatCore.whiskerR at hg9
  have hg9_full := congrArg (fun z => K.hcomp (K.id₂ headR) (K.hcomp z (K.id₂ tailL))) hg9
  rw [K.hR_vcomp, K.hR_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerR_eqToHom₂, K.whiskerR_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hg9_full
  have hr0 := congrArg (fun z => K.hcomp (K.id₂ e3) (K.hcomp (K.id₂ headL) z))
    (K.hcomp_assoc_eq (G.interInv (G.whiskerR₂ γ₁ g₂) α₂)
      (K.id₂ (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂)) (K.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁)))
  rw [K.hcomp_id, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp, K.hL_vcomp,
      K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr0
  have hr1 := K.hcomp_assoc_inv_eq (K.id₂ e3) (K.id₂ headL)
    (K.hcomp (G.interInv (G.whiskerR₂ γ₁ g₂) α₂) (K.id₂ tailL))
  rw [K.hcomp_id] at hr1
  have hr2 := K.hcomp_eqToHom₂_left_comm hhead
    (K.hcomp (G.interInv (G.whiskerR₂ γ₁ g₂) α₂) (K.id₂ tailL))
  have hr3 := K.hcomp_assoc_eq (K.id₂ headR) (K.id₂ (K.eqToHom₁ (G.assoc₁ h₂ g₂ f₃)))
    (K.hcomp (G.interInv (G.whiskerR₂ γ₁ g₂) α₂) (K.id₂ tailL))
  rw [K.hcomp_id] at hr3
  have hr4 := congrArg (K.hcomp (K.id₂ headR))
    (K.hcomp_assoc_inv_eq (K.id₂ (K.eqToHom₁ (G.assoc₁ h₂ g₂ f₃)))
      (G.interInv (G.whiskerR₂ γ₁ g₂) α₂) (K.id₂ tailL))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr4
  have hr5 := congrArg (K.hcomp (K.id₂ headR))
    (K.hcomp_assoc_eq I_ga (K.id₂ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₂))) (K.id₂ tailL))
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂, K.hcomp_id] at hr5
  have hr6 := congrArg (K.hcomp (K.id₂ headR)) (K.hcomp_eqToHom₂_right_comm I_ga htail)
  rw [K.hL_vcomp, K.hL_vcomp, K.whiskerL_eqToHom₂, K.whiskerL_eqToHom₂] at hr6
  have hr7 := K.hcomp_assoc_eq (K.id₂ c2) (K.id₂ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃)))
    (K.hcomp I_ga (K.id₂ tailR))
  rw [K.hcomp_id] at hr7
  rw [K.eqToHom₂_split (congrArg (K.comp₁ e3) (congrArg (K.comp₁ headL) (K.assoc₁ _ _ _))), K.vcomp_assoc, hr0]
  rw [K.eqToHom₂_split (K.assoc₁ e3 headL _).symm, K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ e3 headL _).symm), hr1]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (fun x => K.comp₁ x _) hhead), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (fun x => K.comp₁ x _) hhead)), hr2]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (K.assoc₁ headR _ _), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ headR _ _)), hr3]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (K.assoc₁ (K.eqToHom₁ (G.assoc₁ h₂ g₂ f₃)) _ tailL).symm), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (K.assoc₁ _ _ _).symm)), hr4]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (congrArg (fun x => K.comp₁ x tailL) (G.interSrc_whiskerMid γ₁ g₂ α₂))),
      K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (congrArg (fun x => K.comp₁ x tailL) (G.interSrc_whiskerMid γ₁ g₂ α₂)))),
      hg9_full]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (K.assoc₁ _ (K.eqToHom₁ (G.assoc₁ h₁ g₂ f₂)) tailL)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (K.assoc₁ _ _ tailL))), hr5]
  simp only [K.vcomp_assoc]
  rw [K.eqToHom₂_split (congrArg (K.comp₁ headR) (congrArg (K.comp₁ _) htail)), K.vcomp_assoc,
      ← K.vcomp_assoc (K.eqToHom₂ (congrArg (K.comp₁ headR) (congrArg (K.comp₁ _) htail))), hr6]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.id₂ headR) _), hr7]
  dsimp only [K, c2, e1, I_ga, tailR, assocMga]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq, ← (G.hom a d).hcomp_id]

private theorem assoc_nat_comp_rhs (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    let e3 := K.eqToHom₁ (G.assoc₁ h₃ g₃ f₃)
    K.vcomp
      (K.hcomp
        (K.vcomp
          (K.hcomp (G.whiskerR₃ ((G.hom c d).id₂ ((G.hom c d).comp₁ γ₂ γ₁)) (G.comp₁ g₃ f₃))
            (G.whiskerL₃ h₁ (G.compMapCompHom β₂ β₁ α₂ α₁)))
          (G.compMapCompHom γ₂ γ₁ (G.interSrc β₂ α₂) (G.interSrc β₁ α₁)))
        (K.id₂ e1))
      (K.eqToHom₂ (by
        change K.comp₁ e3 (K.comp₁ (G.interSrc (G.interSrc γ₂ β₂) α₂) (G.interSrc (G.interSrc γ₁ β₁) α₁)) =
               K.comp₁ (K.comp₁ (G.interSrc γ₂ (G.interSrc β₂ α₂)) (G.interSrc γ₁ (G.interSrc β₁ α₁))) e1
        dsimp only [K, e1, e3]; rw [← (G.hom a d).assoc₁, G.assoc_homEq, (G.hom a d).assoc₁, G.assoc_homEq, ← (G.hom a d).assoc₁])) =
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
        (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
          (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))) =
        K.comp₁ (G.interSrc ((G.hom c d).comp₁ γ₂ γ₁) (G.interSrc ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁))) e1
      dsimp only [K, c2, e1]; unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp]
      simp only [(G.hom a d).assoc₁]))
      (K.vcomp (G.assocMcomb γ₂ γ₁ β₂ β₁ α₂ α₁)
        (K.vcomp (K.eqToHom₂ (by
          change K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))) =
            K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
              (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
          dsimp only [K, c2, e1]; unfold GrayCore.interSrc GrayCore.interTgt
          simp only [(G.hom a d).assoc₁]))
          (K.vcomp (G.assocMga γ₂ γ₁ β₂ β₁ α₂ α₁)
            (K.eqToHom₂ (by
              change K.comp₁ e3 (K.comp₁ (G.interSrc (G.interSrc γ₂ β₂) α₂) (G.interSrc (G.interSrc γ₁ β₁) α₁)) =
                K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
                  (K.comp₁ (G.interTgt γ₁ (G.whiskerL₂ g₂ α₂))
                    (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                      (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
              dsimp only [K, c2, e1, e3]
              rw [← (G.hom a d).assoc₁, G.assoc_homEq, (G.hom a d).assoc₁, G.assoc_homEq]
              unfold GrayCore.interSrc GrayCore.interTgt
              rw [G.whiskerL₂_comp, G.whiskerL₂_comp]
              simp only [(G.hom a d).assoc₁]))))) := by
  intro K c2 e1 e3
  unfold compMapCompHom
  rw [G.whiskerR₃_id, G.whiskerL₃_vcomp, G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, G.whiskerL₃_eqToHom₂]
  rw [G.interInv_comp_right γ₁ (G.whiskerR₂ β₂ f₃) (G.whiskerL₂ g₂ α₂)]
  dsimp only [K]
  simp only [(G.hom a d).hR_vcomp, (G.hom a d).hL_vcomp, (G.hom a d).whiskerR_eqToHom₂, (G.hom a d).whiskerL_eqToHom₂,
             (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  have hM_comb :
      (G.hom a d).vcomp
        ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp ((G.hom a d).id₂ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃)))
          ((G.hom a d).hcomp (G.assocIbaRaw h₁ β₁ α₂) ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) ((G.hom a d).id₂ e1)))))
        ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃))
          ((G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))))
            ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) ((G.hom a d).id₂ e1))))) =
      G.assocMcomb γ₂ γ₁ β₂ β₁ α₂ α₁ := by
    dsimp only [c2, e1, assocMcomb]
    rw [(G.hom a d).interchange, (G.hom a d).id_vcomp, (G.hom a d).interchange, (G.hom a d).id_vcomp,
        (G.hom a d).interchange, (G.hom a d).vcomp_id, (G.hom a d).hcomp_id, (G.hom a d).id_vcomp]
  rw [K.eqToHom₂_split (by
        change K.comp₁ (K.comp₁ (G.whiskerR₂ ((G.hom c d).comp₁ γ₂ γ₁) (G.comp₁ g₃ f₃))
          (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.whiskerR₂ β₂ f₃)
            ((G.hom a c).comp₁ (G.interSrc β₁ α₂) (G.whiskerL₂ g₁ α₁))))) e1 =
          K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1]; unfold GrayCore.interSrc
        rw [G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp]
        simp only [(G.hom a d).assoc₁]),
      K.vcomp_assoc, ← K.vcomp_assoc (K.eqToHom₂ _) (K.hcomp (K.hcomp _ _) _), G.assoc_rhs_ba γ₂ γ₁ β₂ β₁ α₂ α₁]
  dsimp only [K]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  congr 1
  rw [K.eqToHom₂_split (by
        change K.comp₁ (K.comp₁ c2 (K.comp₁ (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
          (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂))) (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
          K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1]; unfold GrayCore.interSrc; rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁]),
      (G.hom a d).vcomp_assoc, ← (G.hom a d).vcomp_assoc ((G.hom a d).eqToHom₂ _) ((G.hom a d).hcomp ((G.hom a d).hcomp ((G.hom a d).id₂ c2) _) _), G.assoc_rhs_gb γ₂ γ₁ β₂ β₁ α₂ α₁]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  rw [(G.hom a d).eqToHom₂_rfl, (G.hom a d).id_vcomp, ← (G.hom a d).vcomp_assoc ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp ((G.hom a d).id₂ _) _)), hM_comb]
  congr 1
  rw [(G.hom a d).eqToHom₂_split (by
        change (G.hom a d).comp₁ ((G.hom a d).comp₁ c2 ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
          (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))) (G.whiskerL₂ h₁ (G.interSrc β₁ α₁)))) e1 =
          (G.hom a d).comp₁ c2 ((G.hom a d).comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            ((G.hom a d).comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
              ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
        dsimp only [c2, e1]; unfold GrayCore.interSrc; rw [G.whiskerL₂_comp]; simp only [(G.hom a d).assoc₁]),
      (G.hom a d).vcomp_assoc, ← (G.hom a d).vcomp_assoc ((G.hom a d).eqToHom₂ _) ((G.hom a d).hcomp ((G.hom a d).hcomp ((G.hom a d).id₂ c2) _) _), G.assoc_rhs_ga γ₂ γ₁ β₂ β₁ α₂ α₁]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

private theorem assoc_nat_comp_lhs (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ h₃ : G.Hom₁ c d} {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (γ₂ : G.Hom₂ h₂ h₃) (γ₁ : G.Hom₂ h₁ h₂)
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂)
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    let K := G.hom a d
    let c2 := G.whiskerR₂ γ₂ (G.comp₁ g₃ f₃)
    let e1 := K.eqToHom₁ (G.assoc₁ h₁ g₁ f₁)
    let e3 := K.eqToHom₁ (G.assoc₁ h₃ g₃ f₃)
    K.vcomp (K.eqToHom₂ (G.assoc_homEq ((G.hom c d).comp₁ γ₂ γ₁) ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁)))
      (K.hcomp (K.id₂ e3)
        (K.vcomp
          (K.hcomp (G.whiskerR₃ (G.compMapCompHom γ₂ γ₁ β₂ β₁) f₃)
            (G.whiskerL₃ (G.comp₁ h₁ g₁) ((G.hom a b).id₂ ((G.hom a b).comp₁ α₂ α₁))))
          (G.compMapCompHom (G.interSrc γ₂ β₂) (G.interSrc γ₁ β₁) α₂ α₁))) =
    K.vcomp (K.eqToHom₂ (by
      change K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
        (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
          (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))) =
        K.comp₁ (G.interSrc ((G.hom c d).comp₁ γ₂ γ₁) (G.interSrc ((G.hom b c).comp₁ β₂ β₁) ((G.hom a b).comp₁ α₂ α₁))) e1
      dsimp only [K, c2, e1]; unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerR₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp, G.whiskerL₂_comp]
      simp only [(G.hom a d).assoc₁]))
      (K.vcomp (G.assocMcomb γ₂ γ₁ β₂ β₁ α₂ α₁)
        (K.vcomp (K.eqToHom₂ (by
          change K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))) =
            K.comp₁ c2 (K.comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
              (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₂ α₂)) (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂)))
                (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
          dsimp only [K, c2, e1]; unfold GrayCore.interSrc GrayCore.interTgt
          simp only [(G.hom a d).assoc₁]))
          (K.vcomp (G.assocMga γ₂ γ₁ β₂ β₁ α₂ α₁)
            (K.eqToHom₂ (by
              change K.comp₁ e3 (K.comp₁ (G.interSrc (G.interSrc γ₂ β₂) α₂) (G.interSrc (G.interSrc γ₁ β₁) α₁)) =
                K.comp₁ c2 (K.comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
                  (K.comp₁ (G.interTgt γ₁ (G.whiskerL₂ g₂ α₂))
                    (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                      (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
              dsimp only [K, c2, e1, e3]
              rw [← (G.hom a d).assoc₁, G.assoc_homEq, (G.hom a d).assoc₁, G.assoc_homEq]
              unfold GrayCore.interSrc GrayCore.interTgt
              rw [G.whiskerL₂_comp, G.whiskerL₂_comp]
              simp only [(G.hom a d).assoc₁]))))) := by
  intro K c2 e1 e3
  unfold compMapCompHom
  rw [G.whiskerL₃_id, G.whiskerR₃_vcomp, G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, G.whiskerR₃_eqToHom₂]
  rw [G.interInv_comp_left (G.whiskerR₂ γ₁ g₂) (G.whiskerL₂ h₁ β₁) α₂]
  dsimp only [K]
  simp only [(G.hom a d).hL_vcomp, (G.hom a d).hR_vcomp, (G.hom a d).whiskerL_eqToHom₂, (G.hom a d).whiskerR_eqToHom₂,
             (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  have hM_combL :
      (G.hom a d).vcomp
        ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃))
          ((G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂))))
            ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) ((G.hom a d).id₂ e1)))))
        ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp ((G.hom a d).id₂ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃)))
          ((G.hom a d).hcomp (G.assocIbaRaw h₁ β₁ α₂) ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁))) ((G.hom a d).id₂ e1))))) =
      G.assocMcomb γ₂ γ₁ β₂ β₁ α₂ α₁ := by
    dsimp only [c2, e1, assocMcomb]
    rw [(G.hom a d).interchange, (G.hom a d).id_vcomp, (G.hom a d).interchange, (G.hom a d).vcomp_id,
        (G.hom a d).interchange, (G.hom a d).id_vcomp, (G.hom a d).hcomp_id, (G.hom a d).id_vcomp]
  rw [K.eqToHom₂_split (by
        change K.comp₁ e3 (K.comp₁
          (G.whiskerR₂ ((G.hom b d).comp₁ (G.whiskerR₂ γ₂ g₃) ((G.hom b d).comp₁ (G.interSrc γ₁ β₂) (G.whiskerL₂ h₁ β₁))) f₃)
          (G.whiskerL₂ (G.comp₁ h₁ g₁) ((G.hom a b).comp₁ α₂ α₁))) =
          K.comp₁ c2 (K.comp₁ (G.interSrc γ₁ (G.whiskerR₂ β₂ f₃))
            (K.comp₁ (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
              (K.comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [K, c2, e1, e3]; unfold GrayCore.interSrc
        rw [G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerR₂_comp, G.whiskerL₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂]),
      (G.hom a d).vcomp_assoc, ← (G.hom a d).vcomp_assoc ((G.hom a d).eqToHom₂ _) ((G.hom a d).hcomp ((G.hom a d).id₂ e3) _), G.assoc_lhs_gb γ₂ γ₁ β₂ β₁ α₂ α₁]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  congr 1
  rw [(G.hom a d).eqToHom₂_split (by
        change (G.hom a d).comp₁ e3 ((G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
          ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ (G.whiskerR₂ γ₁ g₂) f₃) (G.interSrc (G.whiskerL₂ h₁ β₁) α₂))
            (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
          (G.hom a d).comp₁ c2 ((G.hom a d).comp₁ (G.interTgt γ₁ (G.whiskerR₂ β₂ f₃))
            ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₃)) (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₂)))
              ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1)))
        dsimp only [c2, e1, e3]; unfold GrayCore.interSrc GrayCore.interTgt
        rw [G.whiskerR₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₁ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂]),
      (G.hom a d).vcomp_assoc, ← (G.hom a d).vcomp_assoc ((G.hom a d).eqToHom₂ _) ((G.hom a d).hcomp ((G.hom a d).id₂ e3) _), G.assoc_lhs_ba γ₂ γ₁ β₂ β₁ α₂ α₁]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_assoc]
  rw [(G.hom a d).eqToHom₂_rfl, (G.hom a d).id_vcomp, ← (G.hom a d).vcomp_assoc ((G.hom a d).hcomp ((G.hom a d).id₂ c2) ((G.hom a d).hcomp (G.interInv γ₁ (G.whiskerR₂ β₂ f₃)) _)), hM_combL]
  congr 1
  rw [(G.hom a d).eqToHom₂_split (by
        change (G.hom a d).comp₁ e3 ((G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ₂ β₂) f₃)
          ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.interSrc (G.whiskerR₂ γ₁ g₂) α₂) (G.whiskerR₂ (G.whiskerL₂ h₁ β₁) f₂))
            (G.whiskerL₂ (G.comp₁ h₁ g₁) α₁))) =
          (G.hom a d).comp₁ c2 ((G.hom a d).comp₁ (G.whiskerL₂ h₂ (G.whiskerR₂ β₂ f₃))
            ((G.hom a d).comp₁ (G.interSrc γ₁ (G.whiskerL₂ g₂ α₂))
              ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerR₂ β₁ f₂))
                ((G.hom a d).comp₁ (G.whiskerL₂ h₁ (G.whiskerL₂ g₁ α₁)) e1))))
        dsimp only [c2, e1, e3]; unfold GrayCore.interSrc
        rw [G.whiskerR₂_comp]
        simp only [(G.hom a d).assoc₁]
        rw [← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₃ g₃ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₃ f₃)), G.whisker_mid₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₂ g₂ f₃)), G.whiskerR_comp₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₃)), G.comp_whiskerL₂, (G.hom a d).assoc₁,
            ← (G.hom a d).assoc₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h₁ g₂ f₂)), G.whisker_mid₂, (G.hom a d).assoc₁,
            G.comp_whiskerL₂]),
      (G.hom a d).vcomp_assoc, ← (G.hom a d).vcomp_assoc ((G.hom a d).eqToHom₂ _) ((G.hom a d).hcomp ((G.hom a d).id₂ e3) _), G.assoc_lhs_ga γ₂ γ₁ β₂ β₁ α₂ α₁]
  simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_eq]

/-- Associator pseudonatural adjoint equivalence
`a : ((-) ⊗ (-)) ⊗ (-) ≃ (-) ⊗ ((-) ⊗ (-))` of `GrayCategory G`.
Its composition coherence (`to_nat_comp`) uses Gray axioms **(G5)–(G9)** together
with middle-four interchange in `(G.hom a d)`. -/
def assocEquiv (G : GrayCategory) (a b c d : G.Obj) :
    PseudonaturalAdjointEquiv
      ((G.compPseudofunctor a b d).comp ((G.compPseudofunctor b c d).prod (Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom a b)))))
      ((G.compPseudofunctor a c d).comp
        (((Pseudofunctor.id (Bicategory.ofStrict2Cat (G.hom c d))).prod (G.compPseudofunctor a b c)).comp
          (Pseudofunctor.prodAssoc (Bicategory.ofStrict2Cat (G.hom c d)) (Bicategory.ofStrict2Cat (G.hom b c)) (Bicategory.ofStrict2Cat (G.hom a b))))) :=
  mkStrictPseudonaturalAdjointEquiv
    (p := fun t => G.assoc₁ t.1.1 t.1.2 t.2)
    (homEq := fun {t₁ t₂} m => G.assoc_homEq m.1.1 m.1.2 m.2)
    (to_nat_naturality := fun {t₁ t₂} {m₁ m₂} Φ =>
      G.assoc_nat_naturality Φ.1.1 Φ.1.2 Φ.2)
    (to_nat_id := fun t => by
      rcases t with ⟨⟨h, g⟩, f⟩
      apply Strict2Cat.IsEqToHom₂.eq
      · exact Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃
                  (Strict2Cat.IsEqToHom₂.vcomp ((G.hom c d).isEqToHom₂_id₂ _) ((G.hom c d).isEqToHom₂_id₂ _)) _)
                (G.isEqToHom₂_whiskerL₃ _
                  (Strict2Cat.IsEqToHom₂.vcomp
                    (Strict2Cat.IsEqToHom₂.hcomp
                      (G.isEqToHom₂_whiskerR₃ ((G.hom b c).isEqToHom₂_id₂ _) _)
                      (G.isEqToHom₂_whiskerL₃ _ ((G.hom a b).isEqToHom₂_id₂ _)))
                    ((G.hom a c).isEqToHom₂_eqToHom₂ _))))
              ((G.hom a d).isEqToHom₂_eqToHom₂ _))
            ((G.hom a d).isEqToHom₂_id₂ _))
          (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a d).isEqToHom₂_eqToHom₂ _) ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      · exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a d).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_whiskerR₃ ((G.hom b d).isEqToHom₂_eqToHom₂ _) _)
                (G.isEqToHom₂_whiskerL₃ _ ((G.hom a b).isEqToHom₂_id₂ _)))
              ((G.hom a d).isEqToHom₂_eqToHom₂ _))))
    (to_nat_comp := fun {t₁ t₂ t₃} m₂ m₁ => by
      rcases t₁ with ⟨⟨h₁, g₁⟩, f₁⟩
      rcases t₂ with ⟨⟨h₂, g₂⟩, f₂⟩
      rcases t₃ with ⟨⟨h₃, g₃⟩, f₃⟩
      rcases m₁ with ⟨⟨γ₁, β₁⟩, α₁⟩
      rcases m₂ with ⟨⟨γ₂, β₂⟩, α₂⟩
      rw [(G.hom a d).whiskerL_eqToHom₂, (G.hom a d).whiskerR_eqToHom₂]
      simp only [(G.hom a d).vcomp_eqToHom₂_eq]
      conv =>
        rhs
        rw [G.whiskerR₃_id, G.whiskerL₃_id, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp, (G.hom c d).id_vcomp]
      rw [G.assoc_nat_comp_lhs γ₂ γ₁ β₂ β₁ α₂ α₁, ← G.assoc_nat_comp_rhs γ₂ γ₁ β₂ β₁ α₂ α₁])

/-! ## 7. Full `GrayCategory → GPSTricategory` Instantiation & DHTT Tricategory -/

/-- Core `GPSTricategoryData` induced by a `GrayCategory G`. -/
abbrev toGPSTricategoryData (G : GrayCategory) : GPSTricategoryData where
  Obj := G.Obj
  hom a b := Bicategory.ofStrict2Cat (G.hom a b)
  comp a b c := G.compPseudofunctor a b c
  unit a := G.unitPseudofunctor a
  assoc a b c d := G.assocEquiv a b c d
  leftUnitor a b := G.leftUnitorEquiv a b
  rightUnitor a b := G.rightUnitorEquiv a b

private theorem toGPS_assoc₂_eq (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.assoc₂ h g f = (G.hom a d).eqToHom₁ (G.assoc₁ h g f) := rfl

private theorem toGPS_leftUnitor₂_eq (G : GrayCategory) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.leftUnitor₂ f = (G.hom a b).eqToHom₁ (G.id_comp₁ f) := rfl

private theorem toGPS_rightUnitor₂_eq (G : GrayCategory) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.rightUnitor₂ f = (G.hom a b).eqToHom₁ (G.comp₁_id f) := rfl

private theorem pentSrc_eq_pentTgt (G : GrayCategory) {a b c d e : G.Obj}
    (k : G.Hom₁ d e) (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.pentSrc k h g f = G.toGPSTricategoryData.pentTgt k h g f := by
  dsimp only [GPSTricategoryData.pentSrc, GPSTricategoryData.pentTgt,
              GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂]
  rw [G.toGPS_assoc₂_eq, G.toGPS_assoc₂_eq, G.toGPS_assoc₂_eq, G.toGPS_assoc₂_eq, G.toGPS_assoc₂_eq]
  dsimp only [toGPSTricategoryData, compPseudofunctor, Bicategory.ofStrict2Cat]
  rw [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_eqToHom₂, G.whiskerR₂_eqToHom₂]
  simp only [GrayCore.eqToHom₂, Strict2Cat.eqToHom₁, (G.hom a e).toStrict2CatCore.eqToHom₁_trans]

private theorem muSrc_eq_muTgt (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.muSrc g f = G.toGPSTricategoryData.muTgt g f := by
  dsimp only [GPSTricategoryData.muSrc, GPSTricategoryData.muTgt,
              GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂]
  rw [G.toGPS_assoc₂_eq, G.toGPS_leftUnitor₂_eq, G.toGPS_rightUnitor₂_eq]
  dsimp only [toGPSTricategoryData, compPseudofunctor, unitPseudofunctor, Bicategory.ofStrict2Cat]
  rw [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_eqToHom₂, G.whiskerR₂_eqToHom₂]
  simp only [GrayCore.eqToHom₂, Strict2Cat.eqToHom₁, (G.hom a c).toStrict2CatCore.eqToHom₁_trans]

private theorem lamSrc_eq_lamTgt (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.lamSrc g f = G.toGPSTricategoryData.lamTgt g f := by
  dsimp only [GPSTricategoryData.lamSrc, GPSTricategoryData.lamTgt,
              GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂]
  rw [G.toGPS_assoc₂_eq, G.toGPS_leftUnitor₂_eq, G.toGPS_leftUnitor₂_eq]
  dsimp only [toGPSTricategoryData, compPseudofunctor, unitPseudofunctor, Bicategory.ofStrict2Cat]
  rw [G.interSrc_id_right, G.whiskerR₂_eqToHom₂]
  simp only [GrayCore.eqToHom₂, Strict2Cat.eqToHom₁, (G.hom a c).toStrict2CatCore.eqToHom₁_trans]

private theorem rhoSrc_eq_rhoTgt (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.rhoSrc g f = G.toGPSTricategoryData.rhoTgt g f := by
  dsimp only [GPSTricategoryData.rhoSrc, GPSTricategoryData.rhoTgt,
              GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂]
  rw [G.toGPS_assoc₂_eq, G.toGPS_rightUnitor₂_eq, G.toGPS_rightUnitor₂_eq]
  dsimp only [toGPSTricategoryData, compPseudofunctor, unitPseudofunctor, Bicategory.ofStrict2Cat]
  rw [G.interSrc_id_left, G.whiskerL₂_eqToHom₂]
  simp only [GrayCore.eqToHom₂, Strict2Cat.eqToHom₁, (G.hom a c).toStrict2CatCore.eqToHom₁_trans]

private theorem isEqToHom₂_comp₃_data (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ g g'} {α₁ α₂ : G.Hom₂ f f'}
    {Ψ : G.Hom₃ β₁ β₂} {Φ : G.Hom₃ α₁ α₂}
    (hΨ : (G.hom b c).IsEqToHom₂ Ψ) (hΦ : (G.hom a b).IsEqToHom₂ Φ) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.comp₃ Ψ Φ) :=
  Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_whiskerR₃ hΨ f') (G.isEqToHom₂_whiskerL₃ g hΦ)

private theorem isEqToHom₂_compMapCompHom_right_eqToHom₁ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β' : G.Hom₂ g₂ g₃) (α' : G.Hom₂ f₂ f₃) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (hf : f₂ = f₃) (hα' : α' = (G.hom a b).eqToHom₁ hf) :
    (G.hom a c).IsEqToHom₂
      ((G.toGPSTricategoryData.comp a b c).mapCompHom
        (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β', α') (β, α)) := by
  cases hf
  subst hα'
  dsimp only [toGPSTricategoryData, compPseudofunctor, compMapCompHom, Strict2Cat.eqToHom₁,
              Strict2CatCore.eqToHom₁]
  rw [G.interInv_id_right β f₂]
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
      ((G.hom a c).isEqToHom₂_eqToHom₂ _))

private theorem isEqToHom₂_compMapCompInv_left_eqToHom₁ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β' : G.Hom₂ g₂ g₃) (α' : G.Hom₂ f₂ f₃) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (hg : g₁ = g₂) (hβ : β = (G.hom b c).eqToHom₁ hg) :
    (G.hom a c).IsEqToHom₂
      ((G.toGPSTricategoryData.comp a b c).mapCompInv
        (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β', α') (β, α)) := by
  cases hg
  subst hβ
  dsimp only [toGPSTricategoryData, compPseudofunctor, compMapCompInv, Strict2Cat.eqToHom₁,
              Strict2CatCore.eqToHom₁]
  have hinv : G.inter ((G.hom b c).id₁ g₁) α' =
      (G.hom a c).eqToHom₂ ((G.interSrc_id_left g₁ α').trans (G.interTgt_id_left g₁ α').symm) := by
    have h1 := G.inter_id_left g₁ α'
    have h2 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g₁ α').symm)) h1
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
        (G.hom a c).vcomp_eqToHom₂_eq] at h2
    exact h2
  rw [hinv]
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
      ((G.hom a c).isEqToHom₂_eqToHom₂ _))

private theorem isEqToHom₂_leftUnitorNat (G : GrayCategory) {a b : G.Obj}
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    (G.hom a b).IsEqToHom₂ (G.toGPSTricategoryData.leftUnitorNat α) := by
  unfold GPSTricategoryData.leftUnitorNat
  exact Strict2Cat.IsEqToHom₂.vcomp
    ((G.hom a b).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
      (G.isEqToHom₂_comp₃_data ((G.hom b b).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_id₂ _)))

private theorem isEqToHom₂_rightUnitorNat (G : GrayCategory) {a b : G.Obj}
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    (G.hom a b).IsEqToHom₂ (G.toGPSTricategoryData.rightUnitorNat α) := by
  unfold GPSTricategoryData.rightUnitorNat
  exact Strict2Cat.IsEqToHom₂.vcomp
    ((G.hom a b).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a b).isEqToHom₂_id₂ _)
      (G.isEqToHom₂_comp₃_data ((G.hom a b).isEqToHom₂_id₂ _) ((G.hom a a).isEqToHom₂_id₂ _)))

private theorem isEqToHom₂_comp2NatR (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₁' g₂' : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (θ₁ : G.Hom₂ g₁ g₁') (θ₂ : G.Hom₂ g₂ g₂')
    (β : G.Hom₂ g₁ g₂) (β' : G.Hom₂ g₁' g₂') (α : G.Hom₂ f₁ f₂)
    (nat : G.Hom₃ ((G.hom b c).comp₁ θ₂ β) ((G.hom b c).comp₁ β' θ₁))
    (hg₁ : g₁ = g₁') (hθ₁ : θ₁ = (G.hom b c).eqToHom₁ hg₁)
    (hnat : (G.hom b c).IsEqToHom₂ nat) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.comp2NatR θ₁ θ₂ β β' α nat) := by
  unfold GPSTricategoryData.comp2NatR
  exact Strict2Cat.IsEqToHom₂.vcomp
    (G.isEqToHom₂_compMapCompInv_left_eqToHom₁ β' α θ₁ ((G.hom a b).id₁ f₁) hg₁ hθ₁)
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_comp₃_data hnat
        (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a b).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _)))
      (G.isEqToHom₂_compMapCompHom_right_eqToHom₁ θ₂ ((G.hom a b).id₁ f₂) β α rfl rfl))

private theorem isEqToHom₂_comp2NatL (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ f₁' f₂' : G.Hom₁ a b}
    (θ₁ : G.Hom₂ f₁ f₁') (θ₂ : G.Hom₂ f₂ f₂')
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ f₁' f₂')
    (nat : G.Hom₃ ((G.hom a b).comp₁ θ₂ α) ((G.hom a b).comp₁ α' θ₁))
    (hf₂ : f₂ = f₂') (hθ₂ : θ₂ = (G.hom a b).eqToHom₁ hf₂)
    (hnat : (G.hom a b).IsEqToHom₂ nat) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.comp2NatL θ₁ θ₂ β α α' nat) := by
  unfold GPSTricategoryData.comp2NatL
  exact Strict2Cat.IsEqToHom₂.vcomp
    (G.isEqToHom₂_compMapCompInv_left_eqToHom₁ β α' ((G.hom b c).id₁ g₁) θ₁ rfl rfl)
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_comp₃_data
        (Strict2Cat.IsEqToHom₂.vcomp ((G.hom b c).isEqToHom₂_eqToHom₂ _) ((G.hom b c).isEqToHom₂_eqToHom₂ _))
        hnat)
      (G.isEqToHom₂_compMapCompHom_right_eqToHom₁ ((G.hom b c).id₁ g₂) θ₂ β α hf₂ hθ₂))

private theorem isEqToHom₂_muSrcNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.muSrcNat β α) := by
  unfold GPSTricategoryData.muSrcNat
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp
        (G.isEqToHom₂_comp2NatL _ _ β _ α (G.toGPSTricategoryData.leftUnitorNat α)
          (G.id_comp₁ f₂) (G.toGPS_leftUnitor₂_eq f₂) (G.isEqToHom₂_leftUnitorNat α))
        ((G.hom a c).isEqToHom₂_id₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _) ((G.hom a c).isEqToHom₂_eqToHom₂ _))
          ((G.hom a c).isEqToHom₂_eqToHom₂ _))))

private theorem isEqToHom₂_muTgtNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.muTgtNat β α) := by
  unfold GPSTricategoryData.muTgtNat
  exact G.isEqToHom₂_comp2NatR _ _ _ β α (G.toGPSTricategoryData.rightUnitorNat β)
    (G.comp₁_id g₁) (G.toGPS_rightUnitor₂_eq g₁) (G.isEqToHom₂_rightUnitorNat β)

private theorem isEqToHom₂_lamSrcNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.lamSrcNat β α) := by
  unfold GPSTricategoryData.lamSrcNat
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_leftUnitorNat _) ((G.hom a c).isEqToHom₂_id₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _) ((G.hom a c).isEqToHom₂_eqToHom₂ _))
          ((G.hom a c).isEqToHom₂_eqToHom₂ _))))

private theorem isEqToHom₂_lamTgtNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.lamTgtNat β α) := by
  unfold GPSTricategoryData.lamTgtNat
  exact G.isEqToHom₂_comp2NatR _ _ _ β α (G.toGPSTricategoryData.leftUnitorNat β)
    (G.id_comp₁ g₁) (G.toGPS_leftUnitor₂_eq g₁) (G.isEqToHom₂_leftUnitorNat β)

private theorem isEqToHom₂_rhoSrcNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.rhoSrcNat β α) := by
  unfold GPSTricategoryData.rhoSrcNat
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp
        (G.isEqToHom₂_comp2NatL _ _ β _ α (G.toGPSTricategoryData.rightUnitorNat α)
          (G.comp₁_id f₂) (G.toGPS_rightUnitor₂_eq f₂) (G.isEqToHom₂_rightUnitorNat α))
        ((G.hom a c).isEqToHom₂_id₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _) ((G.hom a c).isEqToHom₂_eqToHom₂ _))
          ((G.hom a c).isEqToHom₂_eqToHom₂ _))))

private theorem isEqToHom₂_rhoTgtNat (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryData.rhoTgtNat β α) :=
  G.isEqToHom₂_rightUnitorNat _

private theorem isEqToHom₂_pentSrcNat (G : GrayCategory) {a b c d e : G.Obj}
    {k₁ k₂ : G.Hom₁ d e} {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (δ : G.Hom₂ k₁ k₂) (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a e).IsEqToHom₂ (G.toGPSTricategoryData.pentSrcNat δ γ β α) := by
  unfold GPSTricategoryData.pentSrcNat
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp
        (G.isEqToHom₂_comp2NatL _ _ δ _ _ _
          (G.assoc₁ h₂ g₂ f₂) (G.toGPS_assoc₂_eq h₂ g₂ f₂) ((G.hom a d).isEqToHom₂_eqToHom₂ _))
        ((G.hom a e).isEqToHom₂_id₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.vcomp
                (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _) ((G.hom a e).isEqToHom₂_id₂ _))
                ((G.hom a e).isEqToHom₂_eqToHom₂ _))))
          (Strict2Cat.IsEqToHom₂.vcomp
            (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_id₂ _)
              (Strict2Cat.IsEqToHom₂.vcomp
                (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_id₂ _)
                  (G.isEqToHom₂_comp2NatR _ _ _ _ α _
                    (G.assoc₁ k₁ h₁ g₁) (G.toGPS_assoc₂_eq k₁ h₁ g₁) ((G.hom b e).isEqToHom₂_eqToHom₂ _)))
                ((G.hom a e).isEqToHom₂_eqToHom₂ _)))
            ((G.hom a e).isEqToHom₂_eqToHom₂ _)))))

private theorem isEqToHom₂_pentTgtNat (G : GrayCategory) {a b c d e : G.Obj}
    {k₁ k₂ : G.Hom₁ d e} {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (δ : G.Hom₂ k₁ k₂) (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.hom a e).IsEqToHom₂ (G.toGPSTricategoryData.pentTgtNat δ γ β α) := by
  unfold GPSTricategoryData.pentTgtNat
  exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _) ((G.hom a e).isEqToHom₂_id₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a e).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a e).isEqToHom₂_id₂ _) ((G.hom a e).isEqToHom₂_eqToHom₂ _))
          ((G.hom a e).isEqToHom₂_eqToHom₂ _))))

/-- Pre-tricategory induced by a `GrayCategory G`, with canonical `eqToHom₂`
invertible 3-cell modifications `π`, `μ`, `λ`, `ρ` and full modification naturality. -/
abbrev toGPSTricategoryPre (G : GrayCategory) : GPSTricategoryPre where
  toGPSTricategoryData := G.toGPSTricategoryData
  pentHom k h g f := (G.hom _ _).eqToHom₂ (G.pentSrc_eq_pentTgt k h g f)
  pentInv k h g f := (G.hom _ _).eqToHom₂ (G.pentSrc_eq_pentTgt k h g f).symm
  pent_inv_hom _ _ _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_left _
  pent_hom_inv _ _ _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_right _
  pent_nat δ γ β α := Strict2Cat.IsEqToHom₂.eq
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_id₂ _) ((G.hom _ _).isEqToHom₂_eqToHom₂ _))
      (G.isEqToHom₂_pentSrcNat δ γ β α))
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_pentTgtNat δ γ β α)
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_eqToHom₂ _) ((G.hom _ _).isEqToHom₂_id₂ _)))
  muHom g f := (G.hom _ _).eqToHom₂ (G.muSrc_eq_muTgt g f)
  muInv g f := (G.hom _ _).eqToHom₂ (G.muSrc_eq_muTgt g f).symm
  mu_inv_hom _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_left _
  mu_hom_inv _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_right _
  mu_nat β α := Strict2Cat.IsEqToHom₂.eq
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_id₂ _) ((G.hom _ _).isEqToHom₂_eqToHom₂ _))
      (G.isEqToHom₂_muSrcNat β α))
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_muTgtNat β α)
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_eqToHom₂ _) ((G.hom _ _).isEqToHom₂_id₂ _)))
  lamHom g f := (G.hom _ _).eqToHom₂ (G.lamSrc_eq_lamTgt g f)
  lamInv g f := (G.hom _ _).eqToHom₂ (G.lamSrc_eq_lamTgt g f).symm
  lam_inv_hom _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_left _
  lam_hom_inv _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_right _
  lam_nat β α := Strict2Cat.IsEqToHom₂.eq
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_id₂ _) ((G.hom _ _).isEqToHom₂_eqToHom₂ _))
      (G.isEqToHom₂_lamSrcNat β α))
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_lamTgtNat β α)
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_eqToHom₂ _) ((G.hom _ _).isEqToHom₂_id₂ _)))
  rhoHom g f := (G.hom _ _).eqToHom₂ (G.rhoSrc_eq_rhoTgt g f)
  rhoInv g f := (G.hom _ _).eqToHom₂ (G.rhoSrc_eq_rhoTgt g f).symm
  rho_inv_hom _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_left _
  rho_hom_inv _ _ := (G.hom _ _).vcomp_eqToHom₂_cancel_right _
  rho_nat β α := Strict2Cat.IsEqToHom₂.eq
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_id₂ _) ((G.hom _ _).isEqToHom₂_eqToHom₂ _))
      (G.isEqToHom₂_rhoSrcNat β α))
    (Strict2Cat.IsEqToHom₂.vcomp
      (G.isEqToHom₂_rhoTgtNat β α)
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom _ _).isEqToHom₂_eqToHom₂ _) ((G.hom _ _).isEqToHom₂_id₂ _)))

/-! ### `IsEqToHom₂` Closure for `GPSTricategoryPre` Building Blocks -/

private theorem isEqToHom₂_comp₃ (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ g g'} {α₁ α₂ : G.Hom₂ f f'}
    {Ψ : G.Hom₃ β₁ β₂} {Φ : G.Hom₃ α₁ α₂}
    (hΨ : (G.hom b c).IsEqToHom₂ Ψ) (hΦ : (G.hom a b).IsEqToHom₂ Φ) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.comp₃ Ψ Φ) :=
  Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_whiskerR₃ hΨ f') (G.isEqToHom₂_whiskerL₃ g hΦ)

private theorem isEqToHom₂_comp2R_merge (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β : G.Hom₂ g₂ g₃) (α : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.comp2R_merge β α f) := by
  unfold GPSTricategoryPre.comp2R_merge
  apply Strict2Cat.IsEqToHom₂.vcomp
  · exact G.isEqToHom₂_comp₃ ((G.hom b c).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _)
  · dsimp only [toGPSTricategoryPre, toGPSTricategoryData, compPseudofunctor, compMapCompHom]
    rw [G.interInv_id_right α f]
    exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
        ((G.hom a c).isEqToHom₂_eqToHom₂ _))

private theorem isEqToHom₂_comp2R_split (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β : G.Hom₂ g₂ g₃) (α : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.comp2R_split β α f) := by
  unfold GPSTricategoryPre.comp2R_split
  apply Strict2Cat.IsEqToHom₂.vcomp
  · dsimp only [toGPSTricategoryPre, toGPSTricategoryData, compPseudofunctor, compMapCompInv]
    have hinv : G.inter α ((G.hom a b).id₁ f) =
        (G.hom a c).eqToHom₂ ((G.interSrc_id_right α f).trans (G.interTgt_id_right α f).symm) := by
      have h1 := G.inter_id_right α f
      have h2 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_right α f).symm)) h1
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
          (G.hom a c).vcomp_eqToHom₂_eq] at h2
      exact h2
    rw [hinv]
    exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
        ((G.hom a c).isEqToHom₂_eqToHom₂ _))
  · exact G.isEqToHom₂_comp₃ ((G.hom b c).isEqToHom₂_id₂ _) ((G.hom a b).isEqToHom₂_eqToHom₂ _)

private theorem isEqToHom₂_comp2L_merge (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b} (β : G.Hom₂ f₂ f₃) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.comp2L_merge g β α) := by
  unfold GPSTricategoryPre.comp2L_merge
  apply Strict2Cat.IsEqToHom₂.vcomp
  · exact G.isEqToHom₂_comp₃ ((G.hom b c).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _)
  · dsimp only [toGPSTricategoryPre, toGPSTricategoryData, compPseudofunctor, compMapCompHom]
    rw [G.interInv_id_left g β]
    exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
        ((G.hom a c).isEqToHom₂_eqToHom₂ _))

private theorem isEqToHom₂_comp2L_split (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b} (β : G.Hom₂ f₂ f₃) (α : G.Hom₂ f₁ f₂) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.comp2L_split g β α) := by
  unfold GPSTricategoryPre.comp2L_split
  apply Strict2Cat.IsEqToHom₂.vcomp
  · dsimp only [toGPSTricategoryPre, toGPSTricategoryData, compPseudofunctor, compMapCompInv]
    have hinv : G.inter ((G.hom b c).id₁ g) β =
        (G.hom a c).eqToHom₂ ((G.interSrc_id_left g β).trans (G.interTgt_id_left g β).symm) := by
      have h1 := G.inter_id_left g β
      have h2 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g β).symm)) h1
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
          (G.hom a c).vcomp_eqToHom₂_eq] at h2
      exact h2
    rw [hinv]
    exact Strict2Cat.IsEqToHom₂.vcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_id₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a c).isEqToHom₂_eqToHom₂ _) ((G.hom a c).isEqToHom₂_id₂ _)))
        ((G.hom a c).isEqToHom₂_eqToHom₂ _))
  · exact G.isEqToHom₂_comp₃ ((G.hom b c).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _)

private theorem isEqToHom₂_assocNatL (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} (γ : G.Hom₂ h₁ h₂) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.assocNatL γ g f) := by
  unfold GPSTricategoryPre.assocNatL
  exact Strict2Cat.IsEqToHom₂.vcomp
    ((G.hom a d).isEqToHom₂_eqToHom₂ _)
    (Strict2Cat.IsEqToHom₂.hcomp
      (G.isEqToHom₂_comp₃ ((G.hom c d).isEqToHom₂_id₂ _) ((G.hom a c).isEqToHom₂_eqToHom₂ _))
      ((G.hom a d).isEqToHom₂_id₂ _))

private theorem isEqToHom₂_assocNatR (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.assocNatR h g α) := by
  unfold GPSTricategoryPre.assocNatR
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
      (G.isEqToHom₂_comp₃ ((G.hom b d).isEqToHom₂_eqToHom₂ _) ((G.hom a b).isEqToHom₂_id₂ _)))
    ((G.hom a d).isEqToHom₂_eqToHom₂ _)

private theorem isEqToHom₂_assocNatM (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.assocNatM h β f) :=
  (G.hom a d).isEqToHom₂_eqToHom₂ _

private theorem isEqToHom₂_pentHom (G : GrayCategory) {a b c d e : G.Obj}
    (k : G.Hom₁ d e) (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a e).IsEqToHom₂ (G.toGPSTricategoryPre.pentHom k h g f) :=
  (G.hom a e).isEqToHom₂_eqToHom₂ _

private theorem isEqToHom₂_muHom (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.muHom g f) :=
  (G.hom a c).isEqToHom₂_eqToHom₂ _

private theorem isEqToHom₂_lamHom (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.lamHom g f) :=
  (G.hom a c).isEqToHom₂_eqToHom₂ _

private theorem isEqToHom₂_ta1LHS (G : GrayCategory) {z a b c d e : G.Obj}
    (m : G.Hom₁ d e) (k : G.Hom₁ c d) (h : G.Hom₁ b c) (g : G.Hom₁ a b) (f : G.Hom₁ z a) :
    (G.hom z e).IsEqToHom₂ (G.toGPSTricategoryPre.ta1LHS m k h g f) := by
  unfold GPSTricategoryPre.ta1LHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    -- p4
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
      (G.isEqToHom₂_pentHom (G.comp₁ m k) h g f))
    (Strict2Cat.IsEqToHom₂.vcomp
      -- p3
      (Strict2Cat.IsEqToHom₂.vcomp
        ((G.hom z e).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_assocNatR m k _) ((G.hom z e).isEqToHom₂_id₂ _)))
      (Strict2Cat.IsEqToHom₂.vcomp
        -- p2
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.vcomp
            ((G.hom z e).isEqToHom₂_eqToHom₂ _)
            (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _) ((G.hom z e).isEqToHom₂_eqToHom₂ _)))
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_pentHom m k (G.comp₁ h g) f) ((G.hom z e).isEqToHom₂_id₂ _))))
        -- p1
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              ((G.hom z e).isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _) ((G.hom z e).isEqToHom₂_eqToHom₂ _))))
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp
                  (G.isEqToHom₂_comp2R_split _ _ f)
                  (Strict2Cat.IsEqToHom₂.vcomp
                    (G.isEqToHom₂_comp₃ (G.isEqToHom₂_pentHom m k h g) ((G.hom z a).isEqToHom₂_id₂ _))
                    (Strict2Cat.IsEqToHom₂.vcomp
                      (G.isEqToHom₂_comp2R_merge _ _ f)
                      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
                        (G.isEqToHom₂_comp2R_merge _ _ f)))))))))))

private theorem isEqToHom₂_ta1RHS (G : GrayCategory) {z a b c d e : G.Obj}
    (m : G.Hom₁ d e) (k : G.Hom₁ c d) (h : G.Hom₁ b c) (g : G.Hom₁ a b) (f : G.Hom₁ z a) :
    (G.hom z e).IsEqToHom₂ (G.toGPSTricategoryPre.ta1RHS m k h g f) := by
  unfold GPSTricategoryPre.ta1RHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    -- r5
    (Strict2Cat.IsEqToHom₂.vcomp
      ((G.hom z e).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_pentHom m k h (G.comp₁ g f)) ((G.hom z e).isEqToHom₂_id₂ _)))
    (Strict2Cat.IsEqToHom₂.vcomp
      -- r4
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.vcomp
          ((G.hom z e).isEqToHom₂_eqToHom₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _) ((G.hom z e).isEqToHom₂_eqToHom₂ _)))
        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.vcomp
              (Strict2Cat.IsEqToHom₂.hcomp
                (G.isEqToHom₂_comp₃ ((G.hom b e).isEqToHom₂_id₂ _) ((G.hom z b).isEqToHom₂_eqToHom₂ _))
                ((G.hom z e).isEqToHom₂_id₂ _))
              ((G.hom z e).isEqToHom₂_eqToHom₂ _)))))
      (Strict2Cat.IsEqToHom₂.vcomp
        -- r3
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _) ((G.hom z e).isEqToHom₂_eqToHom₂ _))
          (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
            (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_pentHom m (G.comp₁ k h) g f) ((G.hom z e).isEqToHom₂_id₂ _))))
        (Strict2Cat.IsEqToHom₂.vcomp
          -- r2
          (Strict2Cat.IsEqToHom₂.vcomp
            (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
              (Strict2Cat.IsEqToHom₂.vcomp
                ((G.hom z e).isEqToHom₂_eqToHom₂ _)
                (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _) ((G.hom z e).isEqToHom₂_eqToHom₂ _))))
            (Strict2Cat.IsEqToHom₂.vcomp
              ((G.hom z e).isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.hcomp
                (Strict2Cat.IsEqToHom₂.vcomp
                  (G.isEqToHom₂_comp2L_split m _ _)
                  (Strict2Cat.IsEqToHom₂.vcomp
                    (G.isEqToHom₂_comp₃ ((G.hom d e).isEqToHom₂_id₂ _) (G.isEqToHom₂_pentHom k h g f))
                    (Strict2Cat.IsEqToHom₂.vcomp
                      (G.isEqToHom₂_comp2L_merge m _ _)
                      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
                        (G.isEqToHom₂_comp2L_merge m _ _)))))
                ((G.hom z e).isEqToHom₂_id₂ _))))
          -- r1
          (Strict2Cat.IsEqToHom₂.vcomp
            (Strict2Cat.IsEqToHom₂.vcomp
              ((G.hom z e).isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
                (Strict2Cat.IsEqToHom₂.vcomp
                  ((G.hom z e).isEqToHom₂_eqToHom₂ _)
                  (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_id₂ _)
                    (Strict2Cat.IsEqToHom₂.vcomp
                      ((G.hom z e).isEqToHom₂_eqToHom₂ _)
                      (Strict2Cat.IsEqToHom₂.vcomp
                        (Strict2Cat.IsEqToHom₂.hcomp ((G.hom z e).isEqToHom₂_eqToHom₂ _) ((G.hom z e).isEqToHom₂_id₂ _))
                        ((G.hom z e).isEqToHom₂_eqToHom₂ _)))))))
            ((G.hom z e).isEqToHom₂_id₂ _)))))

private theorem isEqToHom₂_ta2LHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta2LHS h g f) := by
  unfold GPSTricategoryPre.ta2LHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (G.isEqToHom₂_assocNatL _ g f)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_lamHom h (G.comp₁ g f)) ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_pentHom (G.id₁ d) h g f)))

private theorem isEqToHom₂_ta2RHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta2RHS h g f) := by
  unfold GPSTricategoryPre.ta2RHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (G.isEqToHom₂_comp₃ (G.isEqToHom₂_lamHom h g) ((G.hom a b).isEqToHom₂_id₂ _))
        (G.isEqToHom₂_comp2R_merge _ _ f)))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_lamHom (G.comp₁ h g) f) ((G.hom a d).isEqToHom₂_id₂ _))
          ((G.hom a d).isEqToHom₂_eqToHom₂ _)))
      (Strict2Cat.IsEqToHom₂.vcomp
        ((G.hom a d).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp
            (Strict2Cat.IsEqToHom₂.vcomp
              ((G.hom a d).isEqToHom₂_eqToHom₂ _)
              (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
                (G.isEqToHom₂_comp₃ ((G.hom d d).isEqToHom₂_id₂ _) ((G.hom a d).isEqToHom₂_id₂ _))))
            ((G.hom a d).isEqToHom₂_id₂ _))
          ((G.hom a d).isEqToHom₂_eqToHom₂ _))))

private theorem isEqToHom₂_ta3LHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta3LHS h g f) := by
  unfold GPSTricategoryPre.ta3LHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (G.isEqToHom₂_assocNatL _ g f)
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_muHom h (G.comp₁ g f)) ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_pentHom h (G.id₁ c) g f)))

private theorem isEqToHom₂_ta3RHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta3RHS h g f) := by
  unfold GPSTricategoryPre.ta3RHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (G.isEqToHom₂_comp₃ (G.isEqToHom₂_muHom h g) ((G.hom a b).isEqToHom₂_id₂ _))
        (G.isEqToHom₂_comp2R_merge _ _ f)))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        ((G.hom a d).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_assocNatM h _ f) ((G.hom a d).isEqToHom₂_id₂ _))
          ((G.hom a d).isEqToHom₂_eqToHom₂ _)))
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp
          (Strict2Cat.IsEqToHom₂.vcomp
            (G.isEqToHom₂_comp₃ ((G.hom c d).isEqToHom₂_id₂ _) (G.isEqToHom₂_lamHom g f))
            (G.isEqToHom₂_comp2L_merge h _ _))
          ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _)))

private theorem isEqToHom₂_rhoHom (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a c).IsEqToHom₂ (G.toGPSTricategoryPre.rhoHom g f) :=
  (G.hom a c).isEqToHom₂_eqToHom₂ _

private theorem isEqToHom₂_ta4LHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta4LHS h g f) := by
  unfold GPSTricategoryPre.ta4LHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_rhoHom (G.comp₁ h g) f))
      ((G.hom a d).isEqToHom₂_eqToHom₂ _))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_assocNatR h g _) ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_pentHom h g f (G.id₁ a))))

private theorem isEqToHom₂_ta4RHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta4RHS h g f) := by
  unfold GPSTricategoryPre.ta4RHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.vcomp
      ((G.hom a d).isEqToHom₂_eqToHom₂ _)
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
        (G.isEqToHom₂_comp₃ ((G.hom a d).isEqToHom₂_id₂ _) ((G.hom a a).isEqToHom₂_id₂ _))))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_rhoHom h (G.comp₁ g f)) ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp
          (Strict2Cat.IsEqToHom₂.vcomp
            (G.isEqToHom₂_comp₃ ((G.hom c d).isEqToHom₂_id₂ _) (G.isEqToHom₂_rhoHom g f))
            (G.isEqToHom₂_comp2L_merge h _ _))
          ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _)))

private theorem isEqToHom₂_ta5LHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta5LHS h g f) := by
  unfold GPSTricategoryPre.ta5LHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_muHom (G.comp₁ h g) f))
      ((G.hom a d).isEqToHom₂_eqToHom₂ _))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_assocNatR h g _) ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _))
      (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _) (G.isEqToHom₂_pentHom h g (G.id₁ b) f)))

private theorem isEqToHom₂_ta5RHS (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a d).IsEqToHom₂ (G.toGPSTricategoryPre.ta5RHS h g f) := by
  unfold GPSTricategoryPre.ta5RHS
  exact Strict2Cat.IsEqToHom₂.vcomp
    (Strict2Cat.IsEqToHom₂.hcomp ((G.hom a d).isEqToHom₂_id₂ _)
      (Strict2Cat.IsEqToHom₂.vcomp
        (G.isEqToHom₂_comp₃ (G.isEqToHom₂_rhoHom h g) ((G.hom a b).isEqToHom₂_id₂ _))
        (G.isEqToHom₂_comp2R_merge _ _ f)))
    (Strict2Cat.IsEqToHom₂.vcomp
      (Strict2Cat.IsEqToHom₂.vcomp ((G.hom a d).isEqToHom₂_eqToHom₂ _)
        (Strict2Cat.IsEqToHom₂.vcomp
          (Strict2Cat.IsEqToHom₂.hcomp (G.isEqToHom₂_assocNatM h _ f) ((G.hom a d).isEqToHom₂_id₂ _))
          ((G.hom a d).isEqToHom₂_eqToHom₂ _)))
      (Strict2Cat.IsEqToHom₂.vcomp
        (Strict2Cat.IsEqToHom₂.hcomp
          (Strict2Cat.IsEqToHom₂.vcomp
            (G.isEqToHom₂_comp₃ ((G.hom c d).isEqToHom₂_id₂ _) (G.isEqToHom₂_muHom g f))
            (G.isEqToHom₂_comp2L_merge h _ _))
          ((G.hom a d).isEqToHom₂_id₂ _))
        ((G.hom a d).isEqToHom₂_eqToHom₂ _)))

/-- **Main Embedding Theorem (`GrayCategory → GPSTricategory`):**
Every `GrayCategory G` canonically defines a genuine weak Gordon–Power–Street
tricategory `G.toGPSTricategory`, satisfying **TA1 (Stasheff `K₅`)**,
**TA2 (Outer-Left Normalization)**, **TA3 (Middle-Left Normalization, Gurski TA2)**,
**TA4 (Outer-Right Normalization)**, and **TA5 (Middle-Right Normalization, Gurski TA3)**
at the level of actual boundary-typed 3-cells. -/
abbrev toGPSTricategory (G : GrayCategory) : GPSTricategory where
  toGPSTricategoryPre := G.toGPSTricategoryPre
  ta1_K5 m k h g f := Strict2Cat.IsEqToHom₂.eq (G.isEqToHom₂_ta1LHS m k h g f) (G.isEqToHom₂_ta1RHS m k h g f)
  ta2_leftNorm h g f := Strict2Cat.IsEqToHom₂.eq (G.isEqToHom₂_ta2LHS h g f) (G.isEqToHom₂_ta2RHS h g f)
  ta3_midNorm h g f := Strict2Cat.IsEqToHom₂.eq (G.isEqToHom₂_ta3LHS h g f) (G.isEqToHom₂_ta3RHS h g f)
  ta4_rightNorm h g f := Strict2Cat.IsEqToHom₂.eq (G.isEqToHom₂_ta4LHS h g f) (G.isEqToHom₂_ta4RHS h g f)
  ta5_midRightNorm h g f := Strict2Cat.IsEqToHom₂.eq (G.isEqToHom₂_ta5LHS h g f) (G.isEqToHom₂_ta5RHS h g f)

end GrayCategory

/-- **Headline Theorem (Syntactic DHTT Weak GPS Tricategory):**
Any directed 3-computad `Ξ` generates a genuine, constructive, boundary-exact
weak Gordon–Power–Street tricategory `dhttGPSTricategory Ξ`. -/
abbrev dhttGPSTricategory (Ξ : Computad3) : GPSTricategory :=
  (dhttGrayCategory Ξ).toGPSTricategory

/-! ## 8. Non-Degeneracy of the GPS Horizontal Compositor `φ²` on `Ξ_dir` -/

namespace NonDegeneracy

/-- **Theorem (Non-Trivial Koszul Sign of the GPS Horizontal Compositor `φ²`):**
In the syntactic weak GPS tricategory `dhttGPSTricategory dirOddComputad.toComputad3`
(where every 1- and 2-generator is strictly directed and irreversible), the
horizontal composition pseudofunctor's compositor 3-cell
`φ²_{(id₂ [g'], α), (β, id₂ [f])}` has Koszul sign `-1` (`true`). -/
theorem dirOdd_gps_compositor_sign :
    SuperGray.sign (dirOddComputad.superFunctor.map₃
      (((dhttGPSTricategory dirOddComputad.toComputad3).comp DirObj.x0 DirObj.x1 DirObj.x2).mapCompHom
        (a := (Path1.single DirGen1.g, Path1.single DirGen1.f))
        (b := (Path1.single DirGen1.g', Path1.single DirGen1.f))
        (c := (Path1.single DirGen1.g', Path1.single DirGen1.f'))
        (((dhttGrayCategory dirOddComputad.toComputad3).hom DirObj.x1 DirObj.x2).id₁ (Path1.single DirGen1.g'), dirAlpha)
        (dirBeta, ((dhttGrayCategory dirOddComputad.toComputad3).hom DirObj.x0 DirObj.x1).id₁ (Path1.single DirGen1.f)))) =
    true := by
  dsimp only [dhttGPSTricategory, GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryPre,
              GrayCategory.toGPSTricategoryData, GrayCategory.compPseudofunctor,
              GrayCategory.compMapCompHom]
  rfl

/-- **Theorem (Strict Non-Degeneracy of the GPS Compositor `φ²`):**
The GPS horizontal compositor `φ²_{(id₂ [g'], α), (β, id₂ [f])}` in
`dhttGPSTricategory dirOddComputad.toComputad3` cannot equal any 3-cell `Φ`
of even Koszul sign (in particular, any `eqToHom₂` or identity-only composite). -/
theorem dirOdd_gps_compositor_ne_even
    (Φ : (dhttGrayCategory dirOddComputad.toComputad3).Hom₃ _ _)
    (heven : SuperGray.sign (dirOddComputad.superFunctor.map₃ Φ) = false) :
    (((dhttGPSTricategory dirOddComputad.toComputad3).comp DirObj.x0 DirObj.x1 DirObj.x2).mapCompHom
      (a := (Path1.single DirGen1.g, Path1.single DirGen1.f))
      (b := (Path1.single DirGen1.g', Path1.single DirGen1.f))
      (c := (Path1.single DirGen1.g', Path1.single DirGen1.f'))
      (((dhttGrayCategory dirOddComputad.toComputad3).hom DirObj.x1 DirObj.x2).id₁ (Path1.single DirGen1.g'), dirAlpha)
      (dirBeta, ((dhttGrayCategory dirOddComputad.toComputad3).hom DirObj.x0 DirObj.x1).id₁ (Path1.single DirGen1.f))) ≠ Φ := by
  intro heq
  have h1 := dirOdd_gps_compositor_sign
  rw [heq, heven] at h1
  exact Bool.false_ne_true h1

end NonDegeneracy

end TriDHTT
