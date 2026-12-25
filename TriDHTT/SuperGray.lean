/-
  TriDHTT — Koszul Sign Gray-Category `𝒢_{ℤ/2}`, `superFunctor`,
  and Non-Degeneracy of the DHTT Gray-Interchanger (`Σ ≠ id`)
  Zero `sorry`, zero `Classical.choice`, zero custom axioms.
-/
import TriDHTT.PhaseGray

set_option autoImplicit false

namespace TriDHTT


/-! ## 1. The Koszul Sign Gray-Category `𝒢_{ℤ/2}` -/

namespace SuperGray

/-- 3-cells of `𝒢_{ℤ/2}`: a sign `s : Bool` (`false = +1`, `true = -1`)
witnessing equality of source and target 2-cell parities. -/
def Super3 (p q : Bool) : Type :=
  { _s : Bool // p = q }

theorem Super3.ext {p q : Bool} {Φ Ψ : Super3 p q} (h : Φ.1 = Ψ.1) : Φ = Ψ :=
  Subtype.ext h

def id₃ (p : Bool) : Super3 p p := ⟨false, rfl⟩

def vcomp₃ {p q r : Bool} (Ψ : Super3 q r) (Φ : Super3 p q) : Super3 p r :=
  ⟨xor Ψ.1 Φ.1, Φ.2.trans Ψ.2⟩

def hcomp₃ {p₁ p₂ q₁ q₂ : Bool} (Ψ : Super3 p₂ q₂) (Φ : Super3 p₁ q₁) :
    Super3 (xor p₂ p₁) (xor q₂ q₁) :=
  ⟨xor Ψ.1 Φ.1, by rw [Φ.2, Ψ.2]⟩

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem bool_and_xor_left (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_right (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Core of the hom strict 2-category of `𝒢_{ℤ/2}`. -/
abbrev homCore : Strict2CatCore where
  Obj := Unit
  Hom _ _ := Bool
  Hom2 {_ _} p q := Super3 p q
  id₁ _ := false
  comp₁ b₂ b₁ := xor b₂ b₁
  id_comp₁ b := bool_false_xor b
  comp₁_id b := bool_xor_false b
  assoc₁ c b a := bool_xor_assoc c b a
  id₂ p := id₃ p
  vcomp Ψ Φ := vcomp₃ Ψ Φ
  id_vcomp Φ := Super3.ext (bool_false_xor Φ.1)
  vcomp_id Φ := Super3.ext (bool_xor_false Φ.1)
  vcomp_assoc Θ Ψ Φ := Super3.ext (bool_xor_assoc Θ.1 Ψ.1 Φ.1)
  hcomp Ψ Φ := hcomp₃ Ψ Φ
  hcomp_id _ _ := Super3.ext rfl
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := Super3.ext (bool_xor_interchange Ψ₂.1 Φ₂.1 Ψ₁.1 Φ₁.1)

@[simp] theorem homCore_eqToHom₁ {p q : Unit} (h : p = q) :
    homCore.eqToHom₁ h = false := by
  cases h; rfl

@[simp] theorem homCore_eqToHom₂ {p q : Unit} {α β : Bool} (h : α = β) :
    (homCore.eqToHom₂ (f := p) (g := q) h).1 = false := by
  cases h; rfl

/-- Hom strict 2-category of `𝒢_{ℤ/2}`. -/
abbrev homStrict2Cat : Strict2Cat where
  toStrict2CatCore := homCore
  id_hcomp Φ := Super3.ext (by
    change xor (homCore.eqToHom₂ _).1 (xor false Φ.1) =
           xor Φ.1 (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, bool_false_xor, bool_false_xor, bool_xor_false])
  hcomp_id_right Φ := Super3.ext (by
    change xor (homCore.eqToHom₂ _).1 (xor Φ.1 false) =
           xor Φ.1 (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, bool_false_xor, bool_xor_false])
  hcomp_assoc Θ Ψ Φ := Super3.ext (by
    change xor (homCore.eqToHom₂ _).1 (xor (xor Θ.1 Ψ.1) Φ.1) =
           xor (xor Θ.1 (xor Ψ.1 Φ.1)) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, bool_false_xor, bool_xor_false, bool_xor_assoc])

/-- The Koszul interchanger `Σ_{b,a} : (b ⊕ a) ⇛ (a ⊕ b)` has sign `b && a` (`(-1)^{|b|·|a|}`). -/
def inter (b a : Bool) : Super3 (xor b a) (xor a b) :=
  ⟨b && a, bool_xor_comm b a⟩

/-- Its inverse `Σ⁻¹_{b,a} : (a ⊕ b) ⇛ (b ⊕ a)` also has sign `b && a`. -/
def interInv (b a : Bool) : Super3 (xor a b) (xor b a) :=
  ⟨b && a, bool_xor_comm a b⟩

/-- **The Koszul Sign Gray-Category `𝒢_{ℤ/2}`.** -/
abbrev superGrayCategory : GrayCategory where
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
  whiskerL₃_id := by intro _ _ _ _ _ _ _; exact Super3.ext rfl
  whiskerL₃_vcomp := by intro _ _ _ _ _ _ _ _ _ _ _; exact Super3.ext rfl
  whiskerL₃_hcomp := by
    intro _ _ _ _ _ _ _ _ _ _ _ Ψ Φ
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor Ψ.1 Φ.1) =
           xor (xor Ψ.1 Φ.1) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, bool_false_xor, bool_xor_false]
  whiskerR₂_id := by intro _ _ _ _ _; rfl
  whiskerR₂_comp := by intro _ _ _ _ _ _ _ _ _; rfl
  whiskerR₃_id := by intro _ _ _ _ _ _ _; exact Super3.ext rfl
  whiskerR₃_vcomp := by intro _ _ _ _ _ _ _ _ _ _ _; exact Super3.ext rfl
  whiskerR₃_hcomp := by
    intro _ _ _ _ _ _ _ _ _ _ Ψ Φ _
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor Ψ.1 Φ.1) =
           xor (xor Ψ.1 Φ.1) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂, bool_false_xor, bool_xor_false]
  id_whiskerL₂ := by
    intro _ _ _ _ a
    change xor false a = xor a false
    rw [bool_false_xor, bool_xor_false]
  whiskerR_id₂ := by
    intro _ _ _ _ b
    change xor false b = xor b false
    rw [bool_false_xor, bool_xor_false]
  comp_whiskerL₂ := by
    intro _ _ _ _ _ _ _ _ a
    change xor false a = xor a false
    rw [bool_false_xor, bool_xor_false]
  whiskerR_comp₂ := by
    intro _ _ _ _ _ _ c _ _
    change xor false c = xor c false
    rw [bool_false_xor, bool_xor_false]
  whisker_mid₂ := by
    intro _ _ _ _ _ _ _ b _
    change xor false b = xor b false
    rw [bool_false_xor, bool_xor_false]
  id_whiskerL₃ := by
    intro _ _ _ _ _ _ Φ
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false Φ.1) =
           xor (xor Φ.1 false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂,
        bool_false_xor, bool_false_xor, bool_xor_false, bool_xor_false]
  whiskerR_id₃ := by
    intro _ _ _ _ _ _ Ψ
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false Ψ.1) =
           xor (xor Ψ.1 false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂,
        bool_false_xor, bool_false_xor, bool_xor_false, bool_xor_false]
  comp_whiskerL₃ := by
    intro _ _ _ _ _ _ _ _ _ _ Φ
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false Φ.1) =
           xor (xor Φ.1 false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂,
        bool_false_xor, bool_false_xor, bool_xor_false, bool_xor_false]
  whiskerR_comp₃ := by
    intro _ _ _ _ _ _ _ _ Θ _ _
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false Θ.1) =
           xor (xor Θ.1 false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂,
        bool_false_xor, bool_false_xor, bool_xor_false, bool_xor_false]
  whisker_mid₃ := by
    intro _ _ _ _ _ _ _ _ _ Ψ _
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false Ψ.1) =
           xor (xor Ψ.1 false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂,
        bool_false_xor, bool_false_xor, bool_xor_false, bool_xor_false]
  inter b a := inter b a
  interInv b a := interInv b a
  inter_inv_comp b a := Super3.ext (bool_xor_self (b && a))
  inter_comp_inv b a := Super3.ext (bool_xor_self (b && a))
  inter_natural := by
    intro _ _ _ _ _ _ _ _ _ _ _ Ψ Φ
    rcases Ψ with ⟨sΨ, hΨ⟩
    rcases Φ with ⟨sΦ, hΦ⟩
    subst hΨ; subst hΦ
    apply Super3.ext
    change xor (xor sΦ sΨ) (_ && _) = xor (_ && _) (xor sΨ sΦ)
    rw [bool_xor_comm sΦ sΨ, bool_xor_comm]
  inter_id_left := by
    intro _ _ _ _ _ _ a
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (false && a) = (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    rfl
  inter_id_right := by
    intro _ _ _ _ _ b _
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (b && false) = (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    cases b <;> rfl
  inter_comp_left := by
    intro _ _ _ _ _ _ _ _ b₂ b₁ a
    apply Super3.ext
    change (xor b₂ b₁ && a) =
           xor (homCore.eqToHom₂ _).1
             (xor (xor (b₂ && a) false)
               (xor (homCore.eqToHom₂ _).1
                 (xor (xor false (b₁ && a)) (homCore.eqToHom₂ _).1)))
    rw [homCore_eqToHom₂, homCore_eqToHom₂, homCore_eqToHom₂]
    cases b₂ <;> cases b₁ <;> cases a <;> rfl
  inter_comp_right := by
    intro _ _ _ _ _ _ _ _ b a₂ a₁
    apply Super3.ext
    change (b && xor a₂ a₁) =
           xor (homCore.eqToHom₂ _).1
             (xor (xor false (b && a₁))
               (xor (homCore.eqToHom₂ _).1
                 (xor (xor (b && a₂) false) (homCore.eqToHom₂ _).1)))
    rw [homCore_eqToHom₂, homCore_eqToHom₂, homCore_eqToHom₂]
    cases b <;> cases a₂ <;> cases a₁ <;> rfl
  inter_whiskerL := by
    intro _ _ _ _ _ _ _ _ _ b a
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false (b && a)) =
           xor (xor (b && a) false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    cases (b && a) <;> rfl
  inter_whiskerR := by
    intro _ _ _ _ _ _ _ _ b a _
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false (b && a)) =
           xor (xor (b && a) false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    cases (b && a) <;> rfl
  inter_whiskerMid := by
    intro _ _ _ _ _ _ c _ _ _ a
    apply Super3.ext
    change xor (homCore.eqToHom₂ _).1 (xor false (c && a)) =
           xor (xor (c && a) false) (homCore.eqToHom₂ _).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    cases (c && a) <;> rfl

/-- Extract the `ℤ/2`-sign (`false = +1`, `true = -1`) of any 3-cell in `𝒢_{ℤ/2}`. -/
def sign {a b : superGrayCategory.Obj} {f g : superGrayCategory.Hom₁ a b}
    {α β : superGrayCategory.Hom₂ f g} (Φ : superGrayCategory.Hom₃ α β) : Bool :=
  Φ.1

/-- Literal endomorphic non-identity in `𝒢_{ℤ/2}`: `Σ_{true, true} ≠ id₃`. -/
theorem superGray_inter_ne_id :
    superGrayCategory.inter (a := ()) (b := ()) (c := ())
      (g := ()) (g' := ()) (f := ()) (f' := ()) true true ≠
    (superGrayCategory.hom () ()).id₂ (xor true true) := by
  intro h
  have hs := congrArg sign h
  exact Bool.false_ne_true hs.symm

end SuperGray

/-! ## 2. The Koszul Sign Functor `superFunctor : ℱ_DHTT(Ξ) → 𝒢_{ℤ/2}` -/

namespace GradedComputad3

open SuperGray

/-- Raw Koszul sign of a raw 3-cell `r : α ⇛ β` in a `GradedComputad3`. -/
def rawSign3 (Ξ : GradedComputad3) :
    ∀ {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
      {α β : Ξ.toComputad3.Cell2 f g}, RawCell3 Ξ.toComputad3 α β → Bool
  | _, _, _, _, _, _, .gen _ => false
  | _, _, _, _, _, _, .id _ => false
  | _, _, _, _, _, _, .vcomp Ψ Φ => xor (Ξ.rawSign3 Ψ) (Ξ.rawSign3 Φ)
  | _, _, _, _, _, _, .hcomp Ψ Φ => xor (Ξ.rawSign3 Ψ) (Ξ.rawSign3 Φ)
  | _, _, _, _, _, _, .whiskerL _ Φ => Ξ.rawSign3 Φ
  | _, _, _, _, _, _, .whiskerR Ψ _ => Ξ.rawSign3 Ψ
  | _, _, _, _, _, _, .inter β α => Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α
  | _, _, _, _, _, _, .interInv β α => Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α

theorem rawCell3_parity (Ξ : GradedComputad3)
    {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
    {α β : Ξ.toComputad3.Cell2 f g} (r : RawCell3 Ξ.toComputad3 α β) :
    Ξ.toComputad3.parity2 α = Ξ.toComputad3.parity2 β := by
  induction r with
  | gen c₃ => exact Ξ.parity3_law c₃
  | id _ => rfl
  | vcomp _ _ ihΨ ihΦ => exact ihΦ.trans ihΨ
  | hcomp _ _ ihΨ ihΦ =>
    simp only [Computad3.parity2_vcomp, ihΨ, ihΦ]
  | whiskerL _ _ ih =>
    simp only [Computad3.parity2_whiskerL, ih]
  | whiskerR _ _ ih =>
    simp only [Computad3.parity2_whiskerR, ih]
  | inter β α =>
    simp only [Computad3.pathInterSrc, Computad3.pathInterTgt,
      Computad3.parity2_vcomp, Computad3.parity2_whiskerR, Computad3.parity2_whiskerL]
    cases Ξ.toComputad3.parity2 β <;> cases Ξ.toComputad3.parity2 α <;> rfl
  | interInv β α =>
    simp only [Computad3.pathInterSrc, Computad3.pathInterTgt,
      Computad3.parity2_vcomp, Computad3.parity2_whiskerR, Computad3.parity2_whiskerL]
    cases Ξ.toComputad3.parity2 β <;> cases Ξ.toComputad3.parity2 α <;> rfl

@[simp] theorem rawSign3_eq (Ξ : GradedComputad3)
    {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
    {α β : Ξ.toComputad3.Cell2 f g} (h : α = β) :
    Ξ.rawSign3 (RawCell3.eq h) = false := by
  cases h; rfl

/-- Every stratum-4 conversion rule `Conv3` preserves `rawSign3`. -/
theorem conv3_sign_eq (Ξ : GradedComputad3)
    {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
    {α β : Ξ.toComputad3.Cell2 f g}
    {r₁ r₂ : RawCell3 Ξ.toComputad3 α β} (h : Conv3 Ξ.toComputad3 r₁ r₂) :
    Ξ.rawSign3 r₁ = Ξ.rawSign3 r₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congVcomp _ _ ih₁ ih₂ => simp only [rawSign3, ih₁, ih₂]
  | congHcomp _ _ ih₁ ih₂ => simp only [rawSign3, ih₁, ih₂]
  | congWhiskerL _ _ ih => exact ih
  | congWhiskerR _ _ ih => exact ih
  | idVcomp Φ =>
    simp only [rawSign3]; cases Ξ.rawSign3 Φ <;> rfl
  | vcompId Φ =>
    simp only [rawSign3]; cases Ξ.rawSign3 Φ <;> rfl
  | vcompAssoc Θ Ψ Φ =>
    simp only [rawSign3]
    cases Ξ.rawSign3 Θ <;> cases Ξ.rawSign3 Ψ <;> cases Ξ.rawSign3 Φ <;> rfl
  | hcompId _ _ => rfl
  | interchange Ψ₂ Ψ₁ Φ₂ Φ₁ =>
    simp only [rawSign3]
    cases Ξ.rawSign3 Ψ₂ <;> cases Ξ.rawSign3 Ψ₁ <;>
    cases Ξ.rawSign3 Φ₂ <;> cases Ξ.rawSign3 Φ₁ <;> rfl
  | idHcomp Φ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Φ <;> rfl
  | hcompIdRight Φ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Φ <;> rfl
  | hcompAssoc Θ Ψ Φ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Θ <;> cases Ξ.rawSign3 Ψ <;> cases Ξ.rawSign3 Φ <;> rfl
  | whiskerLId _ _ => rfl
  | whiskerLVcomp _ _ _ => rfl
  | whiskerLHcomp _ _ _ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 _ <;> cases Ξ.rawSign3 _ <;> rfl
  | whiskerRId _ _ => rfl
  | whiskerRVcomp _ _ _ => rfl
  | whiskerRHcomp _ _ _ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 _ <;> cases Ξ.rawSign3 _ <;> rfl
  | idWhiskerL3 Φ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Φ <;> rfl
  | whiskerRId3 Ψ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Ψ <;> rfl
  | compWhiskerL3 _ _ Φ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Φ <;> rfl
  | whiskerRComp3 Ψ _ _ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Ψ <;> rfl
  | whiskerMid3 _ Ψ _ =>
    simp only [rawSign3, rawSign3_eq]
    cases Ξ.rawSign3 Ψ <;> rfl
  | interInvComp β α =>
    simp only [rawSign3]
    cases (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) <;> rfl
  | interCompInv β α =>
    simp only [rawSign3]
    cases (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) <;> rfl
  | interNatural Ψ Φ =>
    simp only [rawSign3]
    have hΨ := Ξ.rawCell3_parity Ψ
    have hΦ := Ξ.rawCell3_parity Φ
    rw [hΨ, hΦ]
    cases Ξ.rawSign3 Ψ <;> cases Ξ.rawSign3 Φ <;>
    cases Ξ.toComputad3.parity2 _ <;> cases Ξ.toComputad3.parity2 _ <;> rfl
  | interIdLeft _ α =>
    simp only [rawSign3]
    rw [rawSign3_eq, rawSign3_eq]
    simp only [Path2.id, Computad3.parity2]
    rfl
  | interIdRight β _ =>
    simp only [rawSign3]
    rw [rawSign3_eq, rawSign3_eq]
    simp only [Path2.id, Computad3.parity2]
    cases Ξ.toComputad3.parity2 β <;> rfl
  | interCompLeft β₂ β₁ α =>
    simp only [rawSign3, rawSign3_eq, Computad3.parity2_vcomp]
    cases Ξ.toComputad3.parity2 β₂ <;> cases Ξ.toComputad3.parity2 β₁ <;>
    cases Ξ.toComputad3.parity2 α <;> rfl
  | interCompRight β α₂ α₁ =>
    simp only [rawSign3, rawSign3_eq, Computad3.parity2_vcomp]
    cases Ξ.toComputad3.parity2 β <;> cases Ξ.toComputad3.parity2 α₂ <;>
    cases Ξ.toComputad3.parity2 α₁ <;> rfl
  | interWhiskerL _ β α =>
    simp only [rawSign3, rawSign3_eq, Computad3.parity2_whiskerL]
    cases (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) <;> rfl
  | interWhiskerR β α _ =>
    simp only [rawSign3, rawSign3_eq, Computad3.parity2_whiskerR]
    cases (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) <;> rfl
  | interWhiskerMid γ _ α =>
    simp only [rawSign3, rawSign3_eq, Computad3.parity2_whiskerL, Computad3.parity2_whiskerR]
    cases (Ξ.toComputad3.parity2 γ && Ξ.toComputad3.parity2 α) <;> rfl

/-- Constructive lift of the Koszul sign out of `Cell3 := Quot (Conv3 ...)`. -/
def mapSuper3 (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (Φ : Cell3 Ξ.toComputad3 α β) :
    Super3 (Ξ.toComputad3.parity2 α) (Ξ.toComputad3.parity2 β) :=
  Quot.lift
    (fun r => ⟨Ξ.rawSign3 r, Ξ.rawCell3_parity r⟩)
    (fun _ _ h => Super3.ext (Ξ.conv3_sign_eq h))
    Φ

/-- **The Koszul Sign Gray-Functor** `Super : ℱ_DHTT(Ξ) → 𝒢_{ℤ/2}`. -/
def superFunctor (Ξ : GradedComputad3) :
    GrayFunctor (dhttGrayCategory Ξ.toComputad3) superGrayCategory where
  map₀ _ := ()
  map₁ _ := ()
  map₂ α := Ξ.toComputad3.parity2 α
  map₃ Φ := Ξ.mapSuper3 Φ
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ β α := by
    change Ξ.toComputad3.parity2 (Path2.vcomp β α) =
           xor (Ξ.toComputad3.parity2 β) (Ξ.toComputad3.parity2 α)
    erw [Computad3.parity2_vcomp]
    cases Ξ.toComputad3.parity2 α <;> cases Ξ.toComputad3.parity2 β <;> rfl
  map_id₃ _ := Super3.ext rfl
  map_vcomp₃ Φ₂ Φ₁ := by
    refine Quot.inductionOn Φ₂ (fun r₂ => ?_)
    refine Quot.inductionOn Φ₁ (fun r₁ => ?_)
    exact Super3.ext rfl
  map_whiskerL₂ := by
    intro a b c g f f' α
    change xor false (Ξ.toComputad3.parity2 (Path2.whiskerL g α)) =
           xor (Ξ.toComputad3.parity2 α) false
    erw [Computad3.parity2_whiskerL]
    cases Ξ.toComputad3.parity2 α <;> rfl
  map_whiskerR₂ := by
    intro a b c g g' β f
    change xor false (Ξ.toComputad3.parity2 (Path2.whiskerR β f)) =
           xor (Ξ.toComputad3.parity2 β) false
    erw [Computad3.parity2_whiskerR]
    cases Ξ.toComputad3.parity2 β <;> rfl
  map_inter β α hsrc htgt := by
    apply Super3.ext
    change xor (homCore.eqToHom₂ htgt).1
               (xor false (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α)) =
           xor (xor (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) false)
               (homCore.eqToHom₂ hsrc).1
    rw [homCore_eqToHom₂, homCore_eqToHom₂]
    cases (Ξ.toComputad3.parity2 β && Ξ.toComputad3.parity2 α) <;> rfl

end GradedComputad3

/-! ## 3. Non-Degeneracy Witness: Strictly-Directed Odd 3-Computad `Ξ_dir` -/

namespace NonDegeneracy

/-- Objects of the strictly-directed odd 3-computad `Ξ_dir`: `x₀ → x₁ → x₂`. -/
inductive DirObj : Type where
  | x0 | x1 | x2
  deriving DecidableEq

/-- Directed 1-generators of `Ξ_dir` (`f, f' : x0 → x1` and `g, g' : x1 → x2`). -/
inductive DirGen1 : DirObj → DirObj → Type where
  | f  : DirGen1 .x0 .x1
  | f' : DirGen1 .x0 .x1
  | g  : DirGen1 .x1 .x2
  | g' : DirGen1 .x1 .x2

def dirEntropy : DirObj → Nat
  | .x0 => 0
  | .x1 => 1
  | .x2 => 2

def dirDeg1 : ∀ ⦃a b : DirObj⦄, DirGen1 a b → Bidegree
  | _, _, .f  => ⟨1, 0⟩
  | _, _, .f' => ⟨0, 1⟩
  | _, _, .g  => ⟨1, 0⟩
  | _, _, .g' => ⟨0, 1⟩

/-- Directed 2-generators of `Ξ_dir`: `α : [f] ⇒ [f']` and `β : [g] ⇒ [g']`. -/
inductive DirGen2 : ∀ ⦃a b : DirObj⦄, Path1 DirGen1 a b → Path1 DirGen1 a b → Type where
  | alpha : DirGen2 (Path1.single DirGen1.f) (Path1.single DirGen1.f')
  | beta  : DirGen2 (Path1.single DirGen1.g) (Path1.single DirGen1.g')

/-- **Strictly-directed thermodynamic 3-computad `Ξ_dir`** satisfying
`Δ_min(1) = Δ_min(2) = Δ_min(3) = 1` with two composable odd 2-generators `α, β`. -/
def dirOddComputad : GradedComputad3 where
  Obj0 := DirObj
  entropy := dirEntropy
  Gen1 := DirGen1
  deg1Gen := dirDeg1
  mass1_law := fun c => by cases c <;> rfl
  floor1_law := fun c => by cases c <;> decide
  Gen2 := DirGen2
  shift2Gen := fun {_ _ _ _} c => by cases c <;> exact 1
  surf2Gen := fun {_ _ _ _} c => by cases c <;> exact ⟨1, 0⟩
  parity2Gen := fun {_ _ _ _} c => by cases c <;> exact true
  bound2_law := fun c => by cases c <;> decide
  shift2_law := fun c => by cases c <;> rfl
  floor2_law := fun c => by cases c <;> decide
  Gen3 := fun {_ _ _ _} _ _ => Empty
  shift3Gen := fun {_ _ _ _ _ _} c => Empty.elim c
  floor3_law := fun c => Empty.elim c
  bound3_law := fun c => Empty.elim c
  shift3_law := fun c => Empty.elim c
  parity3_law := fun c => Empty.elim c

/-- The syntactic 2-cell `α : [f] ⇒ [f']` in `ℱ_DHTT(Ξ_dir)`. -/
def dirAlpha : dirOddComputad.toComputad3.Cell2
    (Path1.single DirGen1.f) (Path1.single DirGen1.f') :=
  Path2.single DirGen2.alpha

/-- The syntactic 2-cell `β : [g] ⇒ [g']` in `ℱ_DHTT(Ξ_dir)`. -/
def dirBeta : dirOddComputad.toComputad3.Cell2
    (Path1.single DirGen1.g) (Path1.single DirGen1.g') :=
  Path2.single DirGen2.beta

/-- **Theorem (Non-Trivial Koszul Sign of `Σ_{β,α}` in `ℱ_DHTT(Ξ_dir)`):**
In the strictly-directed thermodynamic Gray-category `ℱ_DHTT(Ξ_dir)` (where every
1- and 2-generator is provably irreversible), the Gray interchanger `Σ_{β,α}` has
Koszul sign `-1` (`true`), whereas every identity / strict 3-cell has sign `+1` (`false`). -/
theorem dirOdd_inter_sign :
    SuperGray.sign (dirOddComputad.superFunctor.map₃
      ((dhttGrayCategory dirOddComputad.toComputad3).inter dirBeta dirAlpha)) = true :=
  rfl

/-- **Theorem (Distinctness of Interchanger Boundaries in `ℱ_DHTT(Ξ_dir)`):**
In `ℱ_DHTT(Ξ_dir)`, the source and target 2-cells of `Σ_{β,α}` are syntactically distinct,
so `ℱ_DHTT(Ξ_dir)` does not satisfy strict 2-cell interchange. -/
theorem dirOdd_interSrc_ne_interTgt :
    (dhttGrayCategory dirOddComputad.toComputad3).interSrc dirBeta dirAlpha ≠
    (dhttGrayCategory dirOddComputad.toComputad3).interTgt dirBeta dirAlpha := by
  intro h; cases h

/-- **Theorem (No Even Koszul-Sign Representation of `Σ_{β,α}`):**
`Σ_{β,α}` in `ℱ_DHTT(Ξ_dir)` cannot equal any parallel 3-cell `Φ` whose image under
`superFunctor` has even Koszul sign (`false`). -/
theorem dirOdd_inter_ne_even
    (Φ : (dhttGrayCategory dirOddComputad.toComputad3).Hom₃
      ((dhttGrayCategory dirOddComputad.toComputad3).interSrc dirBeta dirAlpha)
      ((dhttGrayCategory dirOddComputad.toComputad3).interTgt dirBeta dirAlpha))
    (heven : SuperGray.sign (dirOddComputad.superFunctor.map₃ Φ) = false) :
    (dhttGrayCategory dirOddComputad.toComputad3).inter dirBeta dirAlpha ≠ Φ := by
  intro heq
  have h1 := dirOdd_inter_sign
  rw [heq, heven] at h1
  exact Bool.false_ne_true h1

private theorem map₃_eqToHom₂ {G H : GrayCategory} (F : GrayFunctor G H)
    {a b : G.Obj} {f g : G.Hom₁ a b} {α β : G.Hom₂ f g} (h : α = β) :
    F.map₃ ((G.hom a b).eqToHom₂ h) = (H.hom (F.map₀ a) (F.map₀ b)).eqToHom₂ (congrArg F.map₂ h) := by
  cases h; exact F.map_id₃ α

private theorem sign_super_eqToHom₂ {p q : Bool} (h : p = q) :
    SuperGray.sign (a := ()) (b := ()) (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) h) = false := by
  cases h; rfl

private theorem sign_whiskerR_eqToHom₂ {S : GrayCategory} (K : GrayFunctor S SuperGray.superGrayCategory)
    {a b : S.Obj} {f g h : S.Hom₁ a b} {α β : S.Hom₂ g h} (heq : α = β) (γ : S.Hom₂ f g) :
    SuperGray.sign (K.map₃ ((S.hom a b).whiskerR ((S.hom a b).eqToHom₂ heq) γ)) = false := by
  cases heq
  change SuperGray.sign (K.map₃ ((S.hom a b).hcomp ((S.hom a b).id₂ α) ((S.hom a b).id₂ γ))) = false
  rw [(S.hom a b).hcomp_id, K.map_id₃]; rfl

private theorem sign_whiskerL_eqToHom₂ {S : GrayCategory} (K : GrayFunctor S SuperGray.superGrayCategory)
    {a b : S.Obj} {f g h : S.Hom₁ a b} (heq : g = h) {α β : S.Hom₂ f g} (Φ : S.Hom₃ α β) :
    SuperGray.sign (K.map₃ ((S.hom a b).whiskerL (S.eqToHom₂ heq) Φ)) =
    SuperGray.sign (K.map₃ Φ) := by
  cases heq
  have hwl : (S.hom a b).vcomp
      ((S.hom a b).eqToHom₂ ((S.hom a b).id_comp₁ β))
      ((S.hom a b).whiskerL ((S.hom a b).id₁ g) Φ) =
    (S.hom a b).vcomp
      Φ
      ((S.hom a b).eqToHom₂ ((S.hom a b).id_comp₁ α)) :=
    (S.hom a b).id_hcomp Φ
  have hwlK := congrArg (fun z => SuperGray.sign (K.map₃ z)) hwl
  rw [K.map_vcomp₃, K.map_vcomp₃, map₃_eqToHom₂, map₃_eqToHom₂] at hwlK
  change Bool.xor (SuperGray.sign (a := ()) (b := ()) (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)) _ =
         Bool.xor _ (SuperGray.sign (a := ()) (b := ()) (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)) at hwlK
  rw [sign_super_eqToHom₂, sign_super_eqToHom₂, Bool.false_xor, Bool.xor_false] at hwlK
  exact hwlK

/-- **Theorem (Non-Vacuous Functorial No-Strictification):**
No `GrayFunctor` `F : ℱ_DHTT(Ξ_dir) → S` into a Gray-category `S` where
`S.inter (F.map₂ dirBeta) (F.map₂ dirAlpha)` collapses to a canonical `eqToHom₂`
can factor `dirOddComputad.superFunctor` through any `K : GrayFunctor S superGrayCategory`.
In particular, `ℱ_DHTT(Ξ_dir)` cannot collapse to a strict 3-category while preserving
its Koszul sign invariant. -/
theorem dirOdd_no_strict_factorization (S : GrayCategory)
    (F : GrayFunctor (dhttGrayCategory dirOddComputad.toComputad3) S)
    (K : GrayFunctor S SuperGray.superGrayCategory)
    (hS_eq : S.interSrc (F.map₂ dirBeta) (F.map₂ dirAlpha) =
             S.interTgt (F.map₂ dirBeta) (F.map₂ dirAlpha))
    (hS_strict : S.inter (F.map₂ dirBeta) (F.map₂ dirAlpha) =
                 (S.hom (F.map₀ .x0) (F.map₀ .x2)).eqToHom₂ hS_eq) :
    SuperGray.sign (K.map₃ (F.map₃
      ((dhttGrayCategory dirOddComputad.toComputad3).inter dirBeta dirAlpha))) ≠ true := by
  let G := dhttGrayCategory dirOddComputad.toComputad3
  let eq1 := F.map_comp₁ (Path1.single DirGen1.g) (Path1.single DirGen1.f)
  let eq2 := F.map_comp₁ (Path1.single DirGen1.g') (Path1.single DirGen1.f')
  have hF := F.map_inter dirBeta dirAlpha (F.map_interSrc dirBeta dirAlpha) (F.map_interTgt dirBeta dirAlpha)
  rw [hS_strict] at hF
  have hF_sign : SuperGray.sign (K.map₃ (F.map₃ (G.inter dirBeta dirAlpha))) = false := by
    have hL := congrArg K.map₃ hF
    rw [K.map_vcomp₃, K.map_vcomp₃, map₃_eqToHom₂, map₃_eqToHom₂] at hL
    have h1 := sign_whiskerR_eqToHom₂ K hS_eq (S.eqToHom₂ eq1)
    have h3 := sign_whiskerL_eqToHom₂ K eq2 (F.map₃ (G.inter dirBeta dirAlpha))
    have h2 : SuperGray.sign (a := ()) (b := ()) (SuperGray.vcomp₃
        (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)
        (K.map₃ ((S.hom _ _).whiskerL (S.eqToHom₂ eq2) (F.map₃ (G.inter dirBeta dirAlpha))))) =
      SuperGray.sign (a := ()) (b := ()) (SuperGray.vcomp₃
        (K.map₃ ((S.hom _ _).whiskerR ((S.hom _ _).eqToHom₂ hS_eq) (S.eqToHom₂ eq1)))
        (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)) :=
      congrArg SuperGray.sign hL
    change Bool.xor (SuperGray.sign (a := ()) (b := ()) (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)) _ =
           Bool.xor _ (SuperGray.sign (a := ()) (b := ()) (SuperGray.homStrict2Cat.eqToHom₂ (f := ()) (g := ()) _)) at h2
    rw [sign_super_eqToHom₂, sign_super_eqToHom₂, Bool.false_xor, Bool.xor_false] at h2
    exact h3.symm.trans (h2.trans h1)
  rw [hF_sign]
  exact Bool.false_ne_true

end NonDegeneracy

end TriDHTT
