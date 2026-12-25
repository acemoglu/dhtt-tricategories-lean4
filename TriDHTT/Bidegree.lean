/-
  TriDHTT — Bidegree arithmetic & multi-strata shift laws
  Constructive quantitative bidegree monoid `(pos, neg) ∈ ℕ × ℕ`, mass, and polarity shift
  (zero `Classical.choice`), with cancellation and mass lemmas for globular strata.
-/
namespace TriDHTT

/-- Bidegree: `pos` = active (potential) energy `d⁺`,
    `neg` = crystallised (kinetic) memory `d⁻`. -/
@[ext]
structure Bidegree where
  pos : Nat
  neg : Nat
deriving Repr, DecidableEq, Inhabited

namespace Bidegree

def zero : Bidegree := ⟨0, 0⟩

instance : Zero Bidegree where
  zero := zero

def add (d₁ d₂ : Bidegree) : Bidegree :=
  ⟨d₁.pos + d₂.pos, d₁.neg + d₂.neg⟩

instance : Add Bidegree where
  add := add

def smul (k : Nat) (d : Bidegree) : Bidegree :=
  ⟨k * d.pos, k * d.neg⟩

instance : HMul Nat Bidegree Bidegree where
  hMul := smul

def mass (d : Bidegree) : Nat := d.pos + d.neg

/-- Phase shift: `𝒮_Δ(d⁺, d⁻) = (d⁺ − Δ, d⁻ + Δ)` (mass-conserving when `Δ ≤ d⁺`). -/
def shift (Δ : Nat) (d : Bidegree) : Bidegree :=
  ⟨d.pos - Δ, d.neg + Δ⟩

def onePos : Bidegree := ⟨1, 0⟩

theorem zero_eq : (0 : Bidegree) = ⟨0, 0⟩ := rfl
theorem add_def (d₁ d₂ : Bidegree) :
    d₁ + d₂ = ⟨d₁.pos + d₂.pos, d₁.neg + d₂.neg⟩ := rfl
theorem smul_def (k : Nat) (d : Bidegree) :
    k * d = ⟨k * d.pos, k * d.neg⟩ := rfl
theorem mass_def (d : Bidegree) : d.mass = d.pos + d.neg := rfl
theorem shift_def (Δ : Nat) (d : Bidegree) :
    shift Δ d = ⟨d.pos - Δ, d.neg + Δ⟩ := rfl
theorem onePos_def : onePos = ⟨1, 0⟩ := rfl

@[simp] theorem zero_pos : (0 : Bidegree).pos = 0 := rfl
@[simp] theorem zero_neg : (0 : Bidegree).neg = 0 := rfl
@[simp] theorem add_pos (d₁ d₂ : Bidegree) : (d₁ + d₂).pos = d₁.pos + d₂.pos := rfl
@[simp] theorem add_neg (d₁ d₂ : Bidegree) : (d₁ + d₂).neg = d₁.neg + d₂.neg := rfl
@[simp] theorem shift_pos (Δ : Nat) (d : Bidegree) : (shift Δ d).pos = d.pos - Δ := rfl
@[simp] theorem shift_neg (Δ : Nat) (d : Bidegree) : (shift Δ d).neg = d.neg + Δ := rfl

theorem shift_zero (d : Bidegree) : shift 0 d = d := by
  cases d
  rfl

theorem add_comm (d₁ d₂ : Bidegree) : d₁ + d₂ = d₂ + d₁ := by
  cases d₁; cases d₂
  simp only [add_def, Nat.add_comm]

theorem add_assoc (d₁ d₂ d₃ : Bidegree) : d₁ + d₂ + d₃ = d₁ + (d₂ + d₃) := by
  cases d₁; cases d₂; cases d₃
  simp only [add_def, Nat.add_assoc]

theorem add_left_comm (d₁ d₂ d₃ : Bidegree) : d₁ + (d₂ + d₃) = d₂ + (d₁ + d₃) := by
  rw [← add_assoc, add_comm d₁ d₂, add_assoc]

theorem add_right_cancel {a b c : Bidegree} (h : a + c = b + c) : a = b := by
  cases a; cases b; cases c
  apply Bidegree.ext
  · have := congrArg Bidegree.pos h
    simp only [add_def] at this
    exact Nat.add_right_cancel this
  · have := congrArg Bidegree.neg h
    simp only [add_def] at this
    exact Nat.add_right_cancel this

theorem add_left_cancel {a b c : Bidegree} (h : c + a = c + b) : a = b := by
  rw [add_comm c a, add_comm c b] at h
  exact add_right_cancel h

theorem add_zero (d : Bidegree) : d + 0 = d := by
  cases d; simp only [add_def, zero_eq, Nat.add_zero]

theorem zero_add (d : Bidegree) : 0 + d = d := by
  cases d; simp only [add_def, zero_eq, Nat.zero_add]

theorem smul_one (d : Bidegree) : (1 : Nat) * d = d := by
  cases d; simp only [smul_def, Nat.one_mul]

theorem smul_zero_left (d : Bidegree) : (0 : Nat) * d = 0 := by
  cases d; simp only [smul_def, zero_eq, Nat.zero_mul]

theorem smul_zero_right (k : Nat) : k * (0 : Bidegree) = 0 := by
  simp only [smul_def, zero_eq, Nat.mul_zero]

theorem smul_add (k : Nat) (d₁ d₂ : Bidegree) :
    k * (d₁ + d₂) = k * d₁ + k * d₂ := by
  cases d₁; cases d₂
  simp only [smul_def, add_def, Nat.mul_add]

theorem add_smul (k₁ k₂ : Nat) (d : Bidegree) :
    (k₁ + k₂) * d = k₁ * d + k₂ * d := by
  cases d
  simp only [smul_def, add_def, Nat.add_mul]

/-- Mass of zero is zero. -/
@[simp] theorem mass_zero : (0 : Bidegree).mass = 0 := rfl

/-- Mass is a monoid homomorphism `(𝔻, +, 0) → (ℕ, +, 0)`. -/
theorem mass_add (d₁ d₂ : Bidegree) : (d₁ + d₂).mass = d₁.mass + d₂.mass := by
  change (d₁.pos + d₂.pos) + (d₁.neg + d₂.neg) = (d₁.pos + d₁.neg) + (d₂.pos + d₂.neg)
  omega

/-- Zero mass characterizes the zero bidegree. -/
theorem eq_zero_of_mass_eq_zero {d : Bidegree} (h : d.mass = 0) : d = 0 := by
  cases d with | mk dp dn =>
  change dp + dn = 0 at h
  apply Bidegree.ext <;> simp only [zero_pos, zero_neg] <;> omega

/-- Mass conservation under bounded phase shift. -/
theorem mass_shift (Δ : Nat) (d : Bidegree) (h : Δ ≤ d.pos) :
    (shift Δ d).mass = d.mass := by
  change (d.pos - Δ) + (d.neg + Δ) = d.pos + d.neg
  omega

/-- Shift semigroup / additivity law. -/
theorem shift_shift (Δ₁ Δ₂ : Nat) (d : Bidegree)
    (_h₁ : Δ₁ ≤ d.pos) (_h₂ : Δ₂ ≤ d.pos - Δ₁) :
    shift Δ₂ (shift Δ₁ d) = shift (Δ₁ + Δ₂) d := by
  apply Bidegree.ext
  · exact Nat.sub_sub d.pos Δ₁ Δ₂
  · exact Nat.add_assoc d.neg Δ₁ Δ₂

/-- Truncated subtraction on `Nat`: `(a - b) - c = a - (b + c)` unconditionally. -/
theorem shift_shift' (Δ₁ Δ₂ : Nat) (d : Bidegree) :
    shift Δ₂ (shift Δ₁ d) = shift (Δ₁ + Δ₂) d := by
  apply Bidegree.ext
  · exact Nat.sub_sub d.pos Δ₁ Δ₂
  · exact Nat.add_assoc d.neg Δ₁ Δ₂

/-- Left-additivity of phase shift (`Δ ≤ d₁.pos`). -/
theorem shift_add_left (Δ : Nat) (d₁ d₂ : Bidegree) (h : Δ ≤ d₁.pos) :
    shift Δ d₁ + d₂ = shift Δ (d₁ + d₂) := by
  apply Bidegree.ext
  · change (d₁.pos - Δ) + d₂.pos = (d₁.pos + d₂.pos) - Δ
    omega
  · change (d₁.neg + Δ) + d₂.neg = (d₁.neg + d₂.neg) + Δ
    omega

/-- Shift the right summand: `d₁ + 𝒮_Δ(d₂) = 𝒮_Δ(d₁ + d₂)` when `Δ ≤ d₂⁺`. -/
theorem shift_add_right (Δ : Nat) (d₁ d₂ : Bidegree) (h : Δ ≤ d₂.pos) :
    d₁ + shift Δ d₂ = shift Δ (d₁ + d₂) := by
  apply Bidegree.ext
  · change d₁.pos + (d₂.pos - Δ) = (d₁.pos + d₂.pos) - Δ
    omega
  · change d₁.neg + (d₂.neg + Δ) = (d₁.neg + d₂.neg) + Δ
    omega

/-- Parallel shift additivity: `𝒮_{Δ₁}(d₁) + 𝒮_{Δ₂}(d₂) = 𝒮_{Δ₁+Δ₂}(d₁+d₂)`. -/
theorem shift_add_parallel (Δ₁ Δ₂ : Nat) (d₁ d₂ : Bidegree)
    (h₁ : Δ₁ ≤ d₁.pos) (h₂ : Δ₂ ≤ d₂.pos) :
    shift Δ₁ d₁ + shift Δ₂ d₂ = shift (Δ₁ + Δ₂) (d₁ + d₂) := by
  apply Bidegree.ext
  · change (d₁.pos - Δ₁) + (d₂.pos - Δ₂) = (d₁.pos + d₂.pos) - (Δ₁ + Δ₂)
    omega
  · change (d₁.neg + Δ₁) + (d₂.neg + Δ₂) = (d₁.neg + d₂.neg) + (Δ₁ + Δ₂)
    omega

/-- Scalar multiplication compatibility of phase shift. -/
theorem smul_shift (k Δ : Nat) (d : Bidegree) (_h : Δ ≤ d.pos) :
    k * shift Δ d = shift (k * Δ) (k * d) := by
  apply Bidegree.ext
  · change k * (d.pos - Δ) = k * d.pos - k * Δ
    exact Nat.mul_sub_left_distrib k d.pos Δ
  · change k * (d.neg + Δ) = k * d.neg + k * Δ
    exact Nat.mul_add k d.neg Δ

/-- The shift budget `Δ` is uniquely determined by the source and target bidegrees. -/
theorem shift_inj {Δ₁ Δ₂ : Nat} {d : Bidegree}
    (h : shift Δ₁ d = shift Δ₂ d) : Δ₁ = Δ₂ := by
  have hneg : d.neg + Δ₁ = d.neg + Δ₂ := congrArg Bidegree.neg h
  exact Nat.add_left_cancel hneg

/-- Fixing a bidegree under `shift Δ` forces `Δ = 0`. -/
theorem shift_eq_self {Δ : Nat} {d : Bidegree}
    (h : shift Δ d = d) : Δ = 0 := by
  have hneg : d.neg + Δ = d.neg + 0 := by
    rw [Nat.add_zero]
    exact congrArg Bidegree.neg h
  exact Nat.add_left_cancel hneg

/-- Recovering `Δ` explicitly from `d₂ = shift Δ d₁`. -/
theorem shift_budget_eq {Δ : Nat} {d₁ d₂ : Bidegree}
    (h : d₂ = shift Δ d₁) : Δ = d₂.neg - d₁.neg := by
  have hneg : d₂.neg = d₁.neg + Δ := congrArg Bidegree.neg h
  omega

end Bidegree

/-- Effective usage multiplier `r̂ = max(1, r)`. -/
def rhat (r : Nat) : Nat := max 1 r

theorem rhat_zero : rhat 0 = 1 := rfl

theorem rhat_of_pos {r : Nat} (h : 1 ≤ r) : rhat r = r :=
  Nat.max_eq_right h

theorem rhat_ge_one (r : Nat) : 1 ≤ rhat r :=
  Nat.le_max_left 1 r

theorem rhat_eq_ite (r : Nat) : rhat r = if r = 0 then 1 else r := by
  cases r with
  | zero => rfl
  | succ n =>
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [rhat, h1, Nat.max_eq_right, hne, ↓reduceIte]

/-- Dimensional polarity floor: `1` for `1 ≤ k ≤ 3`, `0` for `k ≥ 4`. -/
def deltaMin (k : Nat) : Nat := min 1 (max 0 (4 - k))

theorem deltaMin_le3 {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : deltaMin k = 1 := by
  unfold deltaMin
  omega

theorem deltaMin_ge4 {k : Nat} (hk : 4 ≤ k) : deltaMin k = 0 := by
  unfold deltaMin
  have : 4 - k = 0 := by omega
  simp only [this, Nat.max_eq_left (Nat.zero_le 0), Nat.min_zero]

end TriDHTT
