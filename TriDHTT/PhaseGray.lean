/-
  TriDHTT — Phase Gray-Category `ℙ_𝔻`, Thermodynamic Grading Functor `degFunctor`,
  Multi-Strata Directed Irreversibility (k = 1, 2, 3), and Trajectory Reification
  Zero `sorry`, zero `Classical.choice`, zero custom axioms.
-/
import TriDHTT.SyntacticGray
import TriDHTT.Bicategory

set_option autoImplicit false

namespace TriDHTT


/-! ## 1. The Semantic Phase Gray-Category `ℙ_𝔻` -/

namespace PhaseGray

/-- 1-cells of `ℙ_𝔻`: bidegrees `d : Bidegree` bridging crystal entropies `ε₁ = ε₀ + d.mass`. -/
def Phase1 (ε₀ ε₁ : Nat) : Type :=
  { d : Bidegree // ε₁ = ε₀ + d.mass }

theorem Phase1.ext {ε₀ ε₁ : Nat} {f g : Phase1 ε₀ ε₁} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

def id₁ (ε : Nat) : Phase1 ε ε :=
  ⟨0, by simp only [Bidegree.mass_zero, Nat.add_zero]⟩

def comp₁ {ε₀ ε₁ ε₂ : Nat} (g : Phase1 ε₁ ε₂) (f : Phase1 ε₀ ε₁) : Phase1 ε₀ ε₂ :=
  ⟨g.1 + f.1, by
    have hg := g.2
    have hf := f.2
    rw [Bidegree.mass_add]
    omega⟩

theorem id_comp₁ {ε₀ ε₁ : Nat} (f : Phase1 ε₀ ε₁) : comp₁ (id₁ ε₁) f = f :=
  Phase1.ext (Bidegree.zero_add f.1)

theorem comp₁_id {ε₀ ε₁ : Nat} (f : Phase1 ε₀ ε₁) : comp₁ f (id₁ ε₀) = f :=
  Phase1.ext (Bidegree.add_zero f.1)

theorem assoc₁ {ε₀ ε₁ ε₂ ε₃ : Nat}
    (h : Phase1 ε₂ ε₃) (g : Phase1 ε₁ ε₂) (f : Phase1 ε₀ ε₁) :
    comp₁ (comp₁ h g) f = comp₁ h (comp₁ g f) :=
  Phase1.ext (Bidegree.add_assoc h.1 g.1 f.1)

/-- 2-cells of `ℙ_𝔻`: `(Δ, e)` where `Δ` shifts the 1-bidegree `d₀ ↦ 𝒮_Δ(d₀) = d₁`
and `e : Bidegree` tracks the 2-surface bidegree. -/
def Phase2 {ε₀ ε₁ : Nat} (d₀ d₁ : Phase1 ε₀ ε₁) : Type :=
  { p : Nat × Bidegree // p.1 ≤ d₀.1.pos ∧ d₁.1 = Bidegree.shift p.1 d₀.1 }

theorem Phase2.ext {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁}
    {α β : Phase2 d₀ d₁} (h₁ : α.1.1 = β.1.1) (h₂ : α.1.2 = β.1.2) : α = β :=
  Subtype.ext (Prod.ext h₁ h₂)

def id₂ {ε₀ ε₁ : Nat} (d : Phase1 ε₀ ε₁) : Phase2 d d :=
  ⟨(0, 0), Nat.zero_le _, (Bidegree.shift_zero d.1).symm⟩

def vcomp₂ {ε₀ ε₁ : Nat} {d₀ d₁ d₂ : Phase1 ε₀ ε₁}
    (β : Phase2 d₁ d₂) (α : Phase2 d₀ d₁) : Phase2 d₀ d₂ :=
  ⟨(α.1.1 + β.1.1, β.1.2 + α.1.2), by
    rcases α with ⟨⟨Δ₁, e₁⟩, hαb, hαs⟩
    rcases β with ⟨⟨Δ₂, e₂⟩, hβb, hβs⟩
    dsimp only at hαb hαs hβb hβs ⊢
    rw [hαs] at hβb hβs
    simp only [Bidegree.shift_pos] at hβb
    constructor
    · omega
    · rw [hβs, Bidegree.shift_shift']⟩

theorem id_vcomp₂ {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁} (α : Phase2 d₀ d₁) :
    vcomp₂ (id₂ d₁) α = α :=
  Phase2.ext (Nat.add_zero α.1.1) (Bidegree.zero_add α.1.2)

theorem vcomp₂_id {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁} (α : Phase2 d₀ d₁) :
    vcomp₂ α (id₂ d₀) = α :=
  Phase2.ext (Nat.zero_add α.1.1) (Bidegree.add_zero α.1.2)

theorem vcomp₂_assoc {ε₀ ε₁ : Nat} {d₀ d₁ d₂ d₃ : Phase1 ε₀ ε₁}
    (γ : Phase2 d₂ d₃) (β : Phase2 d₁ d₂) (α : Phase2 d₀ d₁) :
    vcomp₂ (vcomp₂ γ β) α = vcomp₂ γ (vcomp₂ β α) :=
  Phase2.ext (Nat.add_assoc α.1.1 β.1.1 γ.1.1).symm (Bidegree.add_assoc γ.1.2 β.1.2 α.1.2)

/-- Left whiskering of `Phase2` by a 1-cell `g : Phase1 ε₁ ε₂`. -/
def whiskerL₂ {ε₀ ε₁ ε₂ : Nat} (g : Phase1 ε₁ ε₂)
    {f₀ f₁ : Phase1 ε₀ ε₁} (α : Phase2 f₀ f₁) :
    Phase2 (comp₁ g f₀) (comp₁ g f₁) :=
  ⟨α.1, by
    rcases α with ⟨⟨Δ, e⟩, hb, hs⟩
    dsimp only at hb hs ⊢
    constructor
    · change Δ ≤ g.1.pos + f₀.1.pos; omega
    · change g.1 + f₁.1 = Bidegree.shift Δ (g.1 + f₀.1)
      rw [hs, Bidegree.shift_add_right _ _ _ hb]⟩

/-- Right whiskering of `Phase2` by a 1-cell `f : Phase1 ε₀ ε₁`. -/
def whiskerR₂ {ε₀ ε₁ ε₂ : Nat} {g₀ g₁ : Phase1 ε₁ ε₂}
    (β : Phase2 g₀ g₁) (f : Phase1 ε₀ ε₁) :
    Phase2 (comp₁ g₀ f) (comp₁ g₁ f) :=
  ⟨β.1, by
    rcases β with ⟨⟨Δ, e⟩, hb, hs⟩
    dsimp only at hb hs ⊢
    constructor
    · change Δ ≤ g₀.1.pos + f.1.pos; omega
    · change g₁.1 + f.1 = Bidegree.shift Δ (g₀.1 + f.1)
      rw [hs, Bidegree.shift_add_left _ _ _ hb]⟩

/-- 3-cells of `ℙ_𝔻`: 2-surface shift budget `Γ : Nat` shifting `e_α ↦ 𝒮_Γ(e_α) = e_β`
while preserving the 1-shift `Δ_α = Δ_β`. Notice `Phase3 α β` is a `Subsingleton`
because `Γ = e_β⁻ - e_α⁻` is uniquely determined! -/
def Phase3 {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁}
    (α β : Phase2 d₀ d₁) : Type :=
  { Γ : Nat // α.1.1 = β.1.1 ∧ Γ ≤ α.1.2.pos ∧ β.1.2 = Bidegree.shift Γ α.1.2 }

theorem Phase3.ext {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁}
    {α β : Phase2 d₀ d₁} {Φ Ψ : Phase3 α β} (h : Φ.1 = Ψ.1) : Φ = Ψ :=
  Subtype.ext h

instance instSubsingletonPhase3 {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁}
    {α β : Phase2 d₀ d₁} :
    Subsingleton (Phase3 α β) where
  allEq Φ Ψ := by
    apply Phase3.ext
    have hΦ := Bidegree.shift_budget_eq Φ.2.2.2
    have hΨ := Bidegree.shift_budget_eq Ψ.2.2.2
    exact hΦ.trans hΨ.symm

def id₃ {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁} (α : Phase2 d₀ d₁) : Phase3 α α :=
  ⟨0, rfl, Nat.zero_le _, (Bidegree.shift_zero α.1.2).symm⟩

def vcomp₃ {ε₀ ε₁ : Nat} {d₀ d₁ : Phase1 ε₀ ε₁} {α β γ : Phase2 d₀ d₁}
    (Ψ : Phase3 β γ) (Φ : Phase3 α β) : Phase3 α γ :=
  ⟨Φ.1 + Ψ.1, by
    rcases Φ with ⟨Γ₁, h1Φ, hbΦ, hsΦ⟩
    rcases Ψ with ⟨Γ₂, h1Ψ, hbΨ, hsΨ⟩
    dsimp only at h1Φ hbΦ hsΦ h1Ψ hbΨ hsΨ ⊢
    rw [hsΦ] at hbΨ hsΨ
    simp only [Bidegree.shift_pos] at hbΨ
    refine ⟨h1Φ.trans h1Ψ, ?_, ?_⟩
    · omega
    · rw [hsΨ, Bidegree.shift_shift']⟩

def hcomp₃ {ε₀ ε₁ : Nat} {d₀ d₁ d₂ : Phase1 ε₀ ε₁}
    {β₁ β₂ : Phase2 d₁ d₂} {α₁ α₂ : Phase2 d₀ d₁}
    (Ψ : Phase3 β₁ β₂) (Φ : Phase3 α₁ α₂) :
    Phase3 (vcomp₂ β₁ α₁) (vcomp₂ β₂ α₂) :=
  ⟨Ψ.1 + Φ.1, by
    rcases Ψ with ⟨Γ₂, h1Ψ, hbΨ, hsΨ⟩
    rcases Φ with ⟨Γ₁, h1Φ, hbΦ, hsΦ⟩
    dsimp only at h1Ψ hbΨ hsΨ h1Φ hbΦ hsΦ ⊢
    refine ⟨?_, ?_, ?_⟩
    · change α₁.1.1 + β₁.1.1 = α₂.1.1 + β₂.1.1
      rw [h1Φ, h1Ψ]
    · change Γ₂ + Γ₁ ≤ β₁.1.2.pos + α₁.1.2.pos
      omega
    · change β₂.1.2 + α₂.1.2 = Bidegree.shift (Γ₂ + Γ₁) (β₁.1.2 + α₁.1.2)
      rw [hsΨ, hsΦ, Bidegree.shift_add_parallel _ _ _ _ hbΨ hbΦ]⟩

/-- Local `Strict2Cat` for `PhaseGray` homs. -/
abbrev homStrict2Cat (ε₀ ε₁ : Nat) : Strict2Cat where
  Obj := Phase1 ε₀ ε₁
  Hom := Phase2
  Hom2 := Phase3
  id₁ := id₂
  comp₁ := vcomp₂
  id_comp₁ := id_vcomp₂
  comp₁_id := vcomp₂_id
  assoc₁ := vcomp₂_assoc
  id₂ := id₃
  vcomp := vcomp₃
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ := Subsingleton.elim _ _
  hcomp := hcomp₃
  hcomp_id _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _
  id_hcomp _ := Subsingleton.elim _ _
  hcomp_id_right _ := Subsingleton.elim _ _
  hcomp_assoc _ _ _ := Subsingleton.elim _ _

theorem homStrict2Cat_eqToHom₁ {ε₀ ε₁ : Nat} {x y : Phase1 ε₀ ε₁} (p : x = y) :
    ((homStrict2Cat ε₀ ε₁).eqToHom₁ p).1 = (0, 0) := by
  cases p; rfl

instance homStrict2Cat_subsingleton {ε₀ ε₁ : Nat}
    {x y : (homStrict2Cat ε₀ ε₁).Obj}
    (α β : (homStrict2Cat ε₀ ε₁).Hom x y) :
    Subsingleton ((homStrict2Cat ε₀ ε₁).Hom2 α β) :=
  inferInstanceAs (Subsingleton (Phase3 α β))

theorem interSrc_eq_interTgt {ε₀ ε₁ ε₂ : Nat}
    {g g' : Phase1 ε₁ ε₂} {f f' : Phase1 ε₀ ε₁}
    (β : Phase2 g g') (α : Phase2 f f') :
    vcomp₂ (whiskerR₂ β f') (whiskerL₂ g α) =
      vcomp₂ (whiskerL₂ g' α) (whiskerR₂ β f) :=
  Phase2.ext (Nat.add_comm α.1.1 β.1.1) (Bidegree.add_comm β.1.2 α.1.2)

/-- **Semantic Phase Gray-Category `ℙ_𝔻`** constructed purely from `Bidegree`. -/
def phaseGrayCategory : GrayCategory where
  Obj := Nat
  hom := homStrict2Cat
  id₁ := id₁
  comp₁ := comp₁
  id_comp₁ := id_comp₁
  comp₁_id := comp₁_id
  assoc₁ := assoc₁
  whiskerL₂ := whiskerL₂
  whiskerR₂ := whiskerR₂
  whiskerL₃ := by
    intro a b c g f f' α α' Φ
    dsimp only [homStrict2Cat] at *
    exact ⟨Φ.1, Φ.2⟩
  whiskerR₃ := by
    intro a b c g g' β β' Ψ f
    dsimp only [homStrict2Cat] at *
    exact ⟨Ψ.1, Ψ.2⟩
  whiskerL₂_id := fun _ _ => rfl
  whiskerL₂_comp := by
    intro a b c g f₁ f₂ f₃ α₂ α₁
    rfl
  whiskerL₃_id := by
    intro a b c g f f' α
    exact Subsingleton.elim _ _
  whiskerL₃_vcomp := by
    intro a b c g f f' α₁ α₂ α₃ Φ₂ Φ₁
    exact Subsingleton.elim _ _
  whiskerL₃_hcomp := by
    intro a b c g f₁ f₂ f₃ β₁ β₂ α₁ α₂ Ψ Φ
    exact Subsingleton.elim _ _
  whiskerR₂_id := fun _ _ => rfl
  whiskerR₂_comp := by
    intro a b c g₁ g₂ g₃ β₂ β₁ f
    rfl
  whiskerR₃_id := by
    intro a b c g g' β f
    exact Subsingleton.elim _ _
  whiskerR₃_vcomp := by
    intro a b c g g' β₁ β₂ β₃ Ψ₂ Ψ₁ f
    exact Subsingleton.elim _ _
  whiskerR₃_hcomp := by
    intro a b c g₁ g₂ g₃ β₁ β₂ α₁ α₂ Ψ Φ f
    exact Subsingleton.elim _ _
  id_whiskerL₂ := by
    intro a b f f' α
    dsimp only [homStrict2Cat] at f f' α ⊢
    apply Phase2.ext
    · change α.1.1 + ((homStrict2Cat a b).eqToHom₁ (id_comp₁ f')).1.1 =
        ((homStrict2Cat a b).eqToHom₁ (id_comp₁ f)).1.1 + α.1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]; omega
    · change ((homStrict2Cat a b).eqToHom₁ (id_comp₁ f')).1.2 + α.1.2 =
        α.1.2 + ((homStrict2Cat a b).eqToHom₁ (id_comp₁ f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁, Bidegree.zero_add, Bidegree.add_zero]
  whiskerR_id₂ := by
    intro a b g g' β
    dsimp only [homStrict2Cat] at g g' β ⊢
    apply Phase2.ext
    · change β.1.1 + ((homStrict2Cat a b).eqToHom₁ (comp₁_id g')).1.1 =
        ((homStrict2Cat a b).eqToHom₁ (comp₁_id g)).1.1 + β.1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]; omega
    · change ((homStrict2Cat a b).eqToHom₁ (comp₁_id g')).1.2 + β.1.2 =
        β.1.2 + ((homStrict2Cat a b).eqToHom₁ (comp₁_id g)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁, Bidegree.zero_add, Bidegree.add_zero]
  comp_whiskerL₂ := by
    intro a b c d h g f f' α
    dsimp only [homStrict2Cat] at h g f f' α ⊢
    apply Phase2.ext
    · change α.1.1 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f')).1.1 =
        ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.1 + α.1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]; omega
    · change ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f')).1.2 + α.1.2 =
        α.1.2 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁, Bidegree.zero_add, Bidegree.add_zero]
  whiskerR_comp₂ := by
    intro a b c d h h' γ g f
    dsimp only [homStrict2Cat] at h h' γ g f ⊢
    apply Phase2.ext
    · change γ.1.1 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h' g f)).1.1 =
        ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.1 + γ.1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]; omega
    · change ((homStrict2Cat a d).eqToHom₁ (assoc₁ h' g f)).1.2 + γ.1.2 =
        γ.1.2 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁, Bidegree.zero_add, Bidegree.add_zero]
  whisker_mid₂ := by
    intro a b c d h g g' β f
    dsimp only [homStrict2Cat] at h g g' β f ⊢
    apply Phase2.ext
    · change β.1.1 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g' f)).1.1 =
        ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.1 + β.1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]; omega
    · change ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g' f)).1.2 + β.1.2 =
        β.1.2 + ((homStrict2Cat a d).eqToHom₁ (assoc₁ h g f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁, Bidegree.zero_add, Bidegree.add_zero]
  id_whiskerL₃ := by
    intro a b f f' α α' Φ
    exact Subsingleton.elim _ _
  whiskerR_id₃ := by
    intro a b g g' β β' Ψ
    exact Subsingleton.elim _ _
  comp_whiskerL₃ := by
    intro a b c d h g f f' α α' Φ
    exact Subsingleton.elim _ _
  whiskerR_comp₃ := by
    intro a b c d h h' γ γ' Θ g f
    exact Subsingleton.elim _ _
  whisker_mid₃ := by
    intro a b c d h g g' β β' Ψ f
    exact Subsingleton.elim _ _
  inter β α := (homStrict2Cat _ _).eqToHom₂ (interSrc_eq_interTgt β α)
  interInv β α := (homStrict2Cat _ _).eqToHom₂ (interSrc_eq_interTgt β α).symm
  inter_inv_comp := fun _ _ => Subsingleton.elim _ _
  inter_comp_inv := fun _ _ => Subsingleton.elim _ _
  inter_natural := by
    intro a b c g g' f f' β β' α α' Ψ Φ
    exact Subsingleton.elim _ _
  inter_id_left := by
    intro a b c g f f' α
    exact Subsingleton.elim _ _
  inter_id_right := by
    intro a b c g g' β f
    exact Subsingleton.elim _ _
  inter_comp_left := by
    intro a b c g₁ g₂ g₃ f f' β₂ β₁ α
    exact Subsingleton.elim _ _
  inter_comp_right := by
    intro a b c g g' f₁ f₂ f₃ β α₂ α₁
    exact Subsingleton.elim _ _
  inter_whiskerL := by
    intro a b c d h g g' f f' β α
    exact Subsingleton.elim _ _
  inter_whiskerR := by
    intro z a b c g g' f f' β α e
    exact Subsingleton.elim _ _
  inter_whiskerMid := by
    intro a b c d h h' γ g f f' α
    exact Subsingleton.elim _ _

instance phaseGrayCategory_subsingleton {a b : phaseGrayCategory.Obj}
    {f g : phaseGrayCategory.Hom₁ a b} {α β : phaseGrayCategory.Hom₂ f g} :
    Subsingleton (phaseGrayCategory.Hom₃ α β) :=
  instSubsingletonPhase3

end PhaseGray

/-! ## 2. Thermodynamic Grading Gray-Functor `degFunctor` -/

namespace GradedComputad3

open PhaseGray

/-- Map a syntactic 1-cell `f : a → b` to its thermodynamic carrier in `ℙ_𝔻`. -/
def mapPhase1 (Ξ : GradedComputad3) {a b : Ξ.Obj0} (f : Ξ.toComputad3.Cell1 a b) :
    Phase1 (Ξ.entropy a) (Ξ.entropy b) :=
  ⟨Ξ.toComputad3.deg1 f, Ξ.toComputad3.cell1_entropy_law f⟩

/-- Map a syntactic 2-cell `α : f ⇒ g` to its thermodynamic carrier in `ℙ_𝔻`. -/
def mapPhase2 (Ξ : GradedComputad3) {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
    (α : Ξ.toComputad3.Cell2 f g) :
    Phase2 (Ξ.mapPhase1 f) (Ξ.mapPhase1 g) :=
  ⟨(Ξ.toComputad3.shift2 α, Ξ.toComputad3.surf2 α), Ξ.toComputad3.cell2_phase_shift α⟩

/-- Raw 2-surface shift budget `Γ(r)` of a raw 3-cell `r : α ⇛ β`. -/
def rawShift3 (Ξ : GradedComputad3) :
    ∀ {a b : Ξ.Obj0} {f g : Ξ.toComputad3.Cell1 a b}
      {α β : Ξ.toComputad3.Cell2 f g}, RawCell3 Ξ.toComputad3 α β → Nat
  | _, _, _, _, _, _, .gen c₃ => Ξ.shift3Gen c₃
  | _, _, _, _, _, _, .id _ => 0
  | _, _, _, _, _, _, .vcomp Ψ Φ => rawShift3 Ξ Φ + rawShift3 Ξ Ψ
  | _, _, _, _, _, _, .hcomp Ψ Φ => rawShift3 Ξ Ψ + rawShift3 Ξ Φ
  | _, _, _, _, _, _, .whiskerL _ Φ => rawShift3 Ξ Φ
  | _, _, _, _, _, _, .whiskerR Ψ _ => rawShift3 Ξ Ψ
  | _, _, _, _, _, _, .inter _ _ => 0
  | _, _, _, _, _, _, .interInv _ _ => 0

theorem rawCell3_phase_shift (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (r : RawCell3 Ξ.toComputad3 α β) :
    Ξ.toComputad3.shift2 α = Ξ.toComputad3.shift2 β ∧
    Ξ.rawShift3 r ≤ (Ξ.toComputad3.surf2 α).pos ∧
    Ξ.toComputad3.surf2 β = Bidegree.shift (Ξ.rawShift3 r) (Ξ.toComputad3.surf2 α) := by
  induction r with
  | gen c₃ =>
    exact ⟨Ξ.toComputad3.parallel_cell2_shift_eq _ _, Ξ.bound3_law c₃, Ξ.shift3_law c₃⟩
  | id α =>
    exact ⟨rfl, Nat.zero_le _, (Bidegree.shift_zero _).symm⟩
  | vcomp Ψ Φ ihΨ ihΦ =>
    obtain ⟨h1Φ, hbΦ, hsΦ⟩ := ihΦ
    obtain ⟨h1Ψ, hbΨ, hsΨ⟩ := ihΨ
    rw [hsΦ] at hbΨ hsΨ
    simp only [Bidegree.shift_pos] at hbΨ
    refine ⟨h1Φ.trans h1Ψ, ?_, ?_⟩
    · simp only [rawShift3]; omega
    · simp only [rawShift3]; rw [hsΨ, Bidegree.shift_shift']
  | hcomp Ψ Φ ihΨ ihΦ =>
    obtain ⟨h1Ψ, hbΨ, hsΨ⟩ := ihΨ
    obtain ⟨h1Φ, hbΦ, hsΦ⟩ := ihΦ
    refine ⟨?_, ?_, ?_⟩
    · simp only [Computad3.shift2_vcomp, h1Φ, h1Ψ]
    · simp only [rawShift3, Computad3.surf2_vcomp, Bidegree.add_pos]; omega
    · simp only [rawShift3, Computad3.surf2_vcomp]
      rw [hsΨ, hsΦ, Bidegree.shift_add_parallel _ _ _ _ hbΨ hbΦ]
  | whiskerL h Φ ih =>
    obtain ⟨h1, hb, hs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [Computad3.shift2_whiskerL, h1]
    · simpa only [rawShift3, Computad3.surf2_whiskerL] using hb
    · simpa only [rawShift3, Computad3.surf2_whiskerL] using hs
  | whiskerR Ψ k ih =>
    obtain ⟨h1, hb, hs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [Computad3.shift2_whiskerR, h1]
    · simpa only [rawShift3, Computad3.surf2_whiskerR] using hb
    · simpa only [rawShift3, Computad3.surf2_whiskerR] using hs
  | inter β α =>
    refine ⟨?_, Nat.zero_le _, ?_⟩
    · simp only [Computad3.pathInterSrc, Computad3.pathInterTgt,
        Computad3.shift2_vcomp, Computad3.shift2_whiskerR, Computad3.shift2_whiskerL,
        Nat.add_comm]
    · simp only [rawShift3, Bidegree.shift_zero, Computad3.pathInterSrc,
        Computad3.pathInterTgt, Computad3.surf2_vcomp, Computad3.surf2_whiskerR,
        Computad3.surf2_whiskerL, Bidegree.add_comm]
  | interInv β α =>
    refine ⟨?_, Nat.zero_le _, ?_⟩
    · simp only [Computad3.pathInterSrc, Computad3.pathInterTgt,
        Computad3.shift2_vcomp, Computad3.shift2_whiskerR, Computad3.shift2_whiskerL,
        Nat.add_comm]
    · simp only [rawShift3, Bidegree.shift_zero, Computad3.pathInterSrc,
        Computad3.pathInterTgt, Computad3.surf2_vcomp, Computad3.surf2_whiskerR,
        Computad3.surf2_whiskerL, Bidegree.add_comm]

/-- Constructive lift of `Phase3` out of `Cell3 := Quot (Conv3 ...)` using `Subsingleton`. -/
def mapPhase3 (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (Φ : Cell3 Ξ.toComputad3 α β) :
    Phase3 (Ξ.mapPhase2 α) (Ξ.mapPhase2 β) :=
  Quot.lift
    (fun r => ⟨Ξ.rawShift3 r, Ξ.rawCell3_phase_shift r⟩)
    (fun _ _ _ => Subsingleton.elim _ _)
    Φ

@[simp] theorem mapPhase1_id (Ξ : GradedComputad3) (a : Ξ.Obj0) :
    Ξ.mapPhase1 (Path1.id a) = PhaseGray.id₁ (Ξ.entropy a) :=
  Phase1.ext rfl

@[simp] theorem mapPhase1_comp (Ξ : GradedComputad3) {a b c : Ξ.Obj0}
    (g : Ξ.toComputad3.Cell1 b c) (f : Ξ.toComputad3.Cell1 a b) :
    Ξ.mapPhase1 (Path1.comp g f) = PhaseGray.comp₁ (Ξ.mapPhase1 g) (Ξ.mapPhase1 f) :=
  Phase1.ext (Path1.deg_comp Ξ.deg1Gen g f)

@[simp] theorem mapPhase2_id (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    (f : Ξ.toComputad3.Cell1 a b) :
    Ξ.mapPhase2 (Path2.id f) = PhaseGray.id₂ (Ξ.mapPhase1 f) :=
  Phase2.ext rfl rfl

@[simp] theorem mapPhase2_vcomp (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g m : Ξ.toComputad3.Cell1 a b}
    (β : Ξ.toComputad3.Cell2 g m) (α : Ξ.toComputad3.Cell2 f g) :
    Ξ.mapPhase2 (Path2.vcomp β α) = PhaseGray.vcomp₂ (Ξ.mapPhase2 β) (Ξ.mapPhase2 α) :=
  Phase2.ext (Ξ.toComputad3.shift2_vcomp β α) (Ξ.toComputad3.surf2_vcomp β α)

/-- **Thermodynamic Grading Gray-Functor** `Deg : ℱ_DHTT(Ξ) → ℙ_𝔻`. -/
def degFunctor (Ξ : GradedComputad3) :
    GrayFunctor (dhttGrayCategory Ξ.toComputad3) phaseGrayCategory where
  map₀ := by exact Ξ.entropy
  map₁ := by
    intro a b f
    exact Ξ.mapPhase1 f
  map₂ := by
    intro a b f f' α
    exact Ξ.mapPhase2 α
  map₃ := by
    intro a b f f' α α' Φ
    exact Ξ.mapPhase3 Φ
  map_id₁ := by
    intro a
    exact Ξ.mapPhase1_id a
  map_comp₁ := by
    intro a b c g f
    exact Ξ.mapPhase1_comp g f
  map_id₂ := by
    intro a b f
    exact Ξ.mapPhase2_id f
  map_vcomp₂ := by
    intro a b f₁ f₂ f₃ α₂ α₁
    exact Ξ.mapPhase2_vcomp α₂ α₁
  map_id₃ := by
    intro a b f f' α
    exact instSubsingletonPhase3.allEq _ _
  map_vcomp₃ := by
    intro a b f f' α₁ α₂ α₃ Φ₂ Φ₁
    exact instSubsingletonPhase3.allEq _ _
  map_whiskerL₂ := by
    intro a b c g f f' α
    dsimp only [dhttGrayCategory, phaseGrayCategory, Cell3.homStrict2Cat, Cell3.homCore] at *
    apply Phase2.ext
    · change (Ξ.mapPhase2 (Path2.whiskerL g α)).1.1 +
          ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f')).1.1 =
        ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f)).1.1 + (Ξ.mapPhase2 α).1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]
      change Ξ.toComputad3.shift2 (Path2.whiskerL g α) + 0 = 0 + Ξ.toComputad3.shift2 α
      erw [Computad3.shift2_whiskerL]; omega
    · change ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f')).1.2 +
          (Ξ.toComputad3.surf2 (Path2.whiskerL g α)) =
        (Ξ.toComputad3.surf2 α) +
          ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]
      erw [Computad3.surf2_whiskerL]
      rw [Bidegree.zero_add, Bidegree.add_zero]
  map_whiskerR₂ := by
    intro a b c g g' β f
    dsimp only [dhttGrayCategory, phaseGrayCategory, Cell3.homStrict2Cat, Cell3.homCore] at *
    apply Phase2.ext
    · change (Ξ.mapPhase2 (Path2.whiskerR β f)).1.1 +
          ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g' f)).1.1 =
        ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f)).1.1 + (Ξ.mapPhase2 β).1.1
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]
      change Ξ.toComputad3.shift2 (Path2.whiskerR β f) + 0 = 0 + Ξ.toComputad3.shift2 β
      erw [Computad3.shift2_whiskerR]; omega
    · change ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g' f)).1.2 +
          (Ξ.toComputad3.surf2 (Path2.whiskerR β f)) =
        (Ξ.toComputad3.surf2 β) +
          ((homStrict2Cat _ _).eqToHom₁ (Ξ.mapPhase1_comp g f)).1.2
      rw [homStrict2Cat_eqToHom₁, homStrict2Cat_eqToHom₁]
      erw [Computad3.surf2_whiskerR]
      rw [Bidegree.zero_add, Bidegree.add_zero]
  map_inter := fun _ _ _ _ => instSubsingletonPhase3.allEq _ _

end GradedComputad3

/-! ## 3. Multi-Strata Directed Irreversibility & Conservation Theorems -/

namespace Thermodynamics

/-- **k = 1 Strict Acyclicity (Grading-Enforced):**
Because `cell1_entropy_law` forces strictly increasing entropy along every 1-generator
(`Δ_min(1) = 1`), any pair of opposing 1-cells `f : a → b` and `g : b → a` forces
`deg1 f = 0`, `entropy a = entropy b`, and `f.length = 0` (no non-identity 1-cell cycles). -/
theorem acyclic_k1 (Ξ : Computad3) {a b : Ξ.Obj0}
    (f : Ξ.Cell1 a b) (g : Ξ.Cell1 b a) :
    (Ξ.deg1 f).mass = 0 ∧ Ξ.deg1 f = 0 ∧ Ξ.entropy a = Ξ.entropy b ∧ f.length = 0 := by
  have hm : (Ξ.deg1 f).mass = 0 := by
    have hgf : (Ξ.deg1 (Path1.comp g f)).mass = (Ξ.deg1 (Path1.id a)).mass :=
      Ξ.parallel_cell1_iso_mass (Path1.comp g f) (Path1.id a)
    simp only [Computad3.deg1, Path1.deg_comp, Path1.deg_id, Bidegree.mass_add,
      Bidegree.mass_zero] at hgf
    change (Path1.deg Ξ.deg1Gen f).mass = 0
    omega
  have hd : Ξ.deg1 f = 0 := Bidegree.eq_zero_of_mass_eq_zero hm
  have he : Ξ.entropy a = Ξ.entropy b := by
    have hlaw := Ξ.cell1_entropy_law f
    rw [hm, Nat.add_zero] at hlaw
    exact hlaw.symm
  have hlen : f.length = 0 := by
    cases f with
    | id _ => rfl
    | cons s rest =>
      have hs := Ξ.floor1_law s
      have hdm : deltaMin 1 = 1 := deltaMin_le3 (Nat.le_refl 1) (by decide)
      rw [hdm] at hs
      have hm_pos : (Ξ.deg1 (.cons s rest)).mass ≥ 1 := by
        change (Path1.deg Ξ.deg1Gen rest + Ξ.deg1Gen s).mass ≥ 1
        rw [Bidegree.mass_add]
        omega
      omega
  exact ⟨hm, hd, he, hlen⟩

/-- **k = 1 Weak Directed Irreversibility (Immediate Corollary of `acyclic_k1`):**
Any 1-cell `f : a → b` admitting a weak left inverse `g : b → a` (up to any 2-cell)
must have `deg1 f = 0` and `f.length = 0`. -/
theorem irreversible_k1_weak (Ξ : Computad3) {a b : Ξ.Obj0}
    (f : Ξ.Cell1 a b) (g : Ξ.Cell1 b a)
    (_hweak : Nonempty (Ξ.Cell2 (Path1.comp g f) (Path1.id a)) ∨
              Nonempty (Ξ.Cell2 (Path1.id a) (Path1.comp g f))) :
    (Ξ.deg1 f).mass = 0 ∧ Ξ.deg1 f = 0 ∧ Ξ.entropy a = Ξ.entropy b ∧ f.length = 0 :=
  acyclic_k1 Ξ f g

/-- In particular, any 1-cell generator `c₁ : Gen1 a b` admits no reverse 1-cell `g : b → a`
(and hence no weak left inverse up to arbitrary 2-cells). -/
theorem gen1_non_invertible (Ξ : Computad3) {a b : Ξ.Obj0}
    (c₁ : Ξ.Gen1 a b) (g : Ξ.Cell1 b a) :
    (Ξ.Cell2 (Path1.comp g (Path1.single c₁)) (Path1.id a) → False) ∧
    (Ξ.Cell2 (Path1.id a) (Path1.comp g (Path1.single c₁)) → False) := by
  have h := (acyclic_k1 Ξ (Path1.single c₁) g).2.2.2
  simp only [Path1.single, Path1.length] at h
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- **k = 2 Strict Acyclicity (Grading-Enforced):**
Because `floor2_law` enforces positive phase shift on every 2-generator (`Δ_min(2) = 1`),
any pair of opposing 2-cells `α : f ⇒ g` and `β : g ⇒ f` forces `shift2 α = 0`,
`deg1 f = deg1 g`, and `α.length = 0` (no non-identity 2-cell cycles). -/
theorem acyclic_k2 (Ξ : Computad3) {a b : Ξ.Obj0} {f g : Ξ.Cell1 a b}
    (α : Ξ.Cell2 f g) (β : Ξ.Cell2 g f) :
    Ξ.shift2 α = 0 ∧ Ξ.deg1 f = Ξ.deg1 g ∧ α.length = 0 := by
  have hshift : Ξ.shift2 α = 0 := by
    have htot := Ξ.parallel_cell2_shift_eq (Path2.vcomp β α) (Path2.id f)
    rw [Ξ.shift2_vcomp] at htot
    change Ξ.shift2 α + Ξ.shift2 β = 0 at htot
    omega
  have hdeg : Ξ.deg1 f = Ξ.deg1 g := by
    have hs := (Ξ.cell2_phase_shift α).2
    rw [hshift, Bidegree.shift_zero] at hs
    exact hs.symm
  have hlen : α.length = 0 := by
    cases α with
    | nil _ => rfl
    | cons atom _ rest =>
      have hf := Ξ.floor2_law atom.gen
      have hdm : deltaMin 2 = 1 := deltaMin_le3 (by decide) (by decide)
      change Ξ.shift2Gen atom.gen + Ξ.shift2 rest = 0 at hshift
      omega
  exact ⟨hshift, hdeg, hlen⟩

/-- **k = 2 Weak Directed Irreversibility (Immediate Corollary of `acyclic_k2`):**
Any 2-cell `α : f ⇒ g` admitting a weak inverse `β : g ⇒ f` (up to any 3-cell)
must have `shift2 α = 0` and `α.length = 0`. -/
theorem irreversible_k2_weak (Ξ : Computad3) {a b : Ξ.Obj0} {f g : Ξ.Cell1 a b}
    (α : Ξ.Cell2 f g) (β : Ξ.Cell2 g f)
    (_hweak : Nonempty (Cell3 Ξ (Path2.vcomp β α) (Path2.id f)) ∨
              Nonempty (Cell3 Ξ (Path2.id f) (Path2.vcomp β α))) :
    Ξ.shift2 α = 0 ∧ Ξ.deg1 f = Ξ.deg1 g ∧ α.length = 0 :=
  acyclic_k2 Ξ α β

/-- In particular, any 2-cell generator `c₂ : Gen2 f g` admits no reverse 2-cell `β : g ⇒ f`
(and hence no weak inverse up to arbitrary 3-cells). -/
theorem gen2_non_invertible (Ξ : Computad3) {a b : Ξ.Obj0} {f g : Ξ.Cell1 a b}
    (c₂ : Ξ.Gen2 f g) (β : Ξ.Cell2 g f) :
    (Cell3 Ξ (Path2.vcomp β (Path2.single c₂)) (Path2.id f) → False) ∧
    (Cell3 Ξ (Path2.id f) (Path2.vcomp β (Path2.single c₂)) → False) := by
  have h := (acyclic_k2 Ξ (Path2.single c₂) β).2.2
  simp only [Path2.single, Path2.length] at h
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- **k = 3 Surface Mass Conservation & Strict Directed Irreversibility:**
Whenever a 3-cell `Φ : α ⇛ β` exists, `(surf2 α).mass = (surf2 β).mass` and
`Φ` shifts `surf2 α` forward by `Γ = (surf2 β).neg - (surf2 α).neg`. -/
theorem cell3_surf_mass_conservation (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (Φ : Cell3 Ξ.toComputad3 α β) :
    (Ξ.toComputad3.surf2 α).mass = (Ξ.toComputad3.surf2 β).mass ∧
    (Ξ.mapPhase3 Φ).1 ≤ (Ξ.toComputad3.surf2 α).pos ∧
    Ξ.toComputad3.surf2 β = Bidegree.shift (Ξ.mapPhase3 Φ).1 (Ξ.toComputad3.surf2 α) := by
  have hp := (Ξ.mapPhase3 Φ).2
  have hb : (Ξ.mapPhase3 Φ).1 ≤ (Ξ.toComputad3.surf2 α).pos := hp.2.1
  have hs : Ξ.toComputad3.surf2 β = Bidegree.shift (Ξ.mapPhase3 Φ).1 (Ξ.toComputad3.surf2 α) :=
    hp.2.2
  have hm := Bidegree.mass_shift (Ξ.mapPhase3 Φ).1 (Ξ.toComputad3.surf2 α) hb
  rw [← hs] at hm
  exact ⟨hm.symm, hb, hs⟩

theorem irreversible_k3 (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (Φ : Cell3 Ξ.toComputad3 α β) (Ψ : Cell3 Ξ.toComputad3 β α) :
    (Ξ.mapPhase3 Φ).1 = 0 ∧ Ξ.toComputad3.surf2 α = Ξ.toComputad3.surf2 β := by
  let pΦ := Ξ.mapPhase3 Φ
  let pΨ := Ξ.mapPhase3 Ψ
  have hc : pΦ.1 + pΨ.1 = 0 := by
    have hcomp := (PhaseGray.vcomp₃ pΨ pΦ).2.2.2
    exact Bidegree.shift_eq_self hcomp.symm
  have hΓ : pΦ.1 = 0 := by omega
  have hs : Ξ.toComputad3.surf2 β = Bidegree.shift pΦ.1 (Ξ.toComputad3.surf2 α) := pΦ.2.2.2
  rw [hΓ, Bidegree.shift_zero] at hs
  exact ⟨hΓ, hs.symm⟩

/-- In particular, no directed 3-generator `c₃ : Gen3 α β` admits a reverse 3-cell `β ⇛ α`. -/
theorem gen3_non_invertible (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    {f g : Ξ.toComputad3.Cell1 a b} {α β : Ξ.toComputad3.Cell2 f g}
    (c₃ : Ξ.Gen3 α β) :
    Cell3 Ξ.toComputad3 β α → False := by
  intro Ψ
  have h0 := (irreversible_k3 Ξ (Cell3.mk (.gen c₃)) Ψ).1
  have hf := Ξ.floor3_law c₃
  have hdm : deltaMin 3 = 1 := deltaMin_le3 (by decide) (by decide)
  change Ξ.shift3Gen c₃ = 0 at h0
  omega

/-- **k = 4 Groupoid Collapse:** Stratum-4 conversion `Conv3` is a symmetric
equivalence relation (`Δ_min(4) = 0`), so every conversion witness has an inverse
and collapses to propositional equality in `Cell3`. -/
theorem groupoid_collapse_k4 (Ξ : Computad3) {a b : Ξ.Obj0}
    {f g : Ξ.Cell1 a b} {α β : Ξ.Cell2 f g}
    {Φ Ψ : RawCell3 Ξ α β} (h : Conv3 Ξ Φ Ψ) :
    Conv3 Ξ Ψ Φ ∧ Cell3.mk Φ = Cell3.mk Ψ :=
  ⟨Conv3.symm h, Quot.sound h⟩

/-! ## 4. Bridge from Operational Trajectory Witnesses (`reify₂`) -/

/-- An operational trajectory witness of budget `Δ ≥ 1` from an active
term at `⟨Δ, d₀⁻⟩` to a crystal endpoint at `⟨0, d₀⁻ + Δ⟩` canonically reifies
into a genuinely boundary-typed directed 2-generator `f_act ⇒ f_cryst` between
parallel directed 1-generators from the initial anchor `d₀⁻` to `d₀⁻ + Δ`. -/
structure ReifiedTrajectory where
  d0Neg : Nat
  delta : Nat
  hdelta : 1 ≤ delta

inductive ReifyGen1 (r : ReifiedTrajectory) : Nat → Nat → Type where
  | active : ReifyGen1 r r.d0Neg (r.d0Neg + r.delta)
  | crystal : ReifyGen1 r r.d0Neg (r.d0Neg + r.delta)

inductive ReifyGen2 (r : ReifiedTrajectory) :
    ∀ ⦃a b : Nat⦄, Path1 (ReifyGen1 r) a b → Path1 (ReifyGen1 r) a b → Type where
  | eval2 : ReifyGen2 r (Path1.single ReifyGen1.active) (Path1.single ReifyGen1.crystal)

def reifyDeg1 {r : ReifiedTrajectory} : ∀ ⦃a b : Nat⦄, ReifyGen1 r a b → Bidegree
  | _, _, .active => ⟨r.delta, 0⟩
  | _, _, .crystal => ⟨0, r.delta⟩

/-- The `Computad3` induced by an operational normalisation trajectory witness,
reconciling iso-mass reduction (`Δ` potential → `Δ` kinetic) with
globular hetero-mass 1-cells and phase-shifting 2-cells. -/
def reifyComputad (r : ReifiedTrajectory) : Computad3 where
  Obj0 := Nat
  entropy ε := ε
  Gen1 := ReifyGen1 r
  deg1Gen := @reifyDeg1 r
  mass1_law c₁ := by
    cases c₁
    · change r.d0Neg + r.delta = r.d0Neg + (r.delta + 0); omega
    · change r.d0Neg + r.delta = r.d0Neg + (0 + r.delta); omega
  floor1_law c₁ := by
    have hdm : deltaMin 1 = 1 := deltaMin_le3 (Nat.le_refl 1) (by decide)
    have hd := r.hdelta
    cases c₁
    · change deltaMin 1 ≤ r.delta + 0; omega
    · change deltaMin 1 ≤ 0 + r.delta; omega
  Gen2 := ReifyGen2 r
  shift2Gen := fun {_ _ _ _} _ => r.delta
  surf2Gen := fun {_ _ _ _} _ => ⟨0, r.delta⟩
  parity2Gen := fun {_ _ _ _} _ => false
  bound2_law := fun {_ _ _ _} c₂ => by
    cases c₂
    change r.delta ≤ (0 + (⟨r.delta, 0⟩ : Bidegree)).pos
    simp only [Bidegree.add_pos, Bidegree.zero_pos]
    omega
  shift2_law := fun {_ _ _ _} c₂ => by
    cases c₂
    apply Bidegree.ext
    · change 0 + 0 = (0 + r.delta) - r.delta; omega
    · change 0 + r.delta = (0 + 0) + r.delta; omega
  floor2_law := fun {_ _ _ _} _ => by
    have hdm : deltaMin 2 = 1 := deltaMin_le3 (by decide) (by decide)
    have hd := r.hdelta
    omega
  Gen3 := fun {_ _ _ _} _ _ => Empty
  shift3Gen := fun {_ _ _ _ _ _} c₃ => nomatch c₃
  floor3_law := fun {_ _ _ _ _ _} c₃ => nomatch c₃

/-- The canonical reified 2-cell `eval₂ : f_act ⇒ f_cryst` inside `dhttGrayCategory (reifyComputad r)`. -/
def reifiedEval2 (r : ReifiedTrajectory) :
    Path2 (Gen1 := (reifyComputad r).Gen1) (reifyComputad r).Gen2
      (Path1.single (Gen1 := (reifyComputad r).Gen1) ReifyGen1.active)
      (Path1.single (Gen1 := (reifyComputad r).Gen1) ReifyGen1.crystal) :=
  Path2.single ReifyGen2.eval2

end Thermodynamics

end TriDHTT
