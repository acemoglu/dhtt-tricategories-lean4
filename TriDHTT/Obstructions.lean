/-
  TriDHTT — Obstruction Theorems (Grading vs. Tricategorical Coherence)
  Kernel-verified proofs that a naive composition surcharge `+⟨1,0⟩` and
  unrestricted polarity floor `Δ_min(k) = 1` on all cells mathematically
  contradict both Gray-category and weak GPS tricategory axioms.
-/
import TriDHTT.Bidegree

namespace TriDHTT.Obstructions


/-- **Obstruction O1 (Composition surcharge vs. strict unit laws).**
Any grading satisfying a naive composition surcharge rule
`deg(comp g f) = deg g + deg f + ⟨1, 0⟩` contradicts a strict unit law
`comp idc f = f`, regardless of `deg idc`. This rules out both strict 1-cell
units (Gray) and strict vertical units of 2- and 3-cells (Gray AND weak GPS). -/
theorem obstruction_O1_surcharge_vs_strict_unit
    {C : Type} (comp : C → C → C) (idc f : C) (deg : C → Bidegree)
    (hdeg : ∀ g h, deg (comp g h) = deg g + deg h + Bidegree.onePos)
    (hunit : comp idc f = f) : False := by
  have h : (deg f).pos = (deg idc).pos + (deg f).pos + 1 := by
    have h0 := congrArg Bidegree.pos (hdeg idc f)
    rw [hunit] at h0
    exact h0
  omega

/-- **Obstruction O2 (Composition surcharge + directed migration vs. weak units).**
If higher cells shift bidegrees exclusively via `Bidegree.shift Δ` (which never
increases `.pos`), then once `comp idc f` incurs the `+⟨1,0⟩` surcharge, no cell
can target `comp idc f` from `f`. Hence the left unitor `l : idc ∘ f ⇒ f` has no
pseudo-inverse `f ⇒ idc ∘ f` and cannot form a GPS adjoint equivalence. -/
theorem obstruction_O2_surcharge_vs_weak_unitor_inverse
    (df did : Bidegree) (Δ : Nat) :
    Bidegree.shift Δ df ≠ did + df + Bidegree.onePos := by
  intro h
  have h' : df.pos - Δ = did.pos + df.pos + 1 := congrArg Bidegree.pos h
  omega

/-- **Obstruction O3 (Uniform polarity floor vs. invertible structural cells).**
If every cell in stratum `k ≤ 3` has migration `≥ deltaMin k = 1`, and migration
is additive under vertical composition with identities at `0`, then no cell in
stratum `k ≤ 3` has a right (or left) inverse. This precludes the Gray
interchanger `Σ` (k = 3) as well as GPS associators/unitors (k = 2) and
pentagonator/unity modifications (k = 3) unless structural cells sit at `0`. -/
theorem obstruction_O3_polarity_floor_vs_structural_inverse
    {C : Type} (comp : C → C → C) (idc a b : C) (mig : C → Nat)
    (k : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hadd : ∀ x y, mig (comp x y) = mig x + mig y)
    (hid : mig idc = 0)
    (hfloor : deltaMin k ≤ mig a)
    (hinv : comp a b = idc) : False := by
  have hdm : deltaMin k = 1 := deltaMin_le3 hk1 hk3
  have hc : mig (comp a b) = mig a + mig b := hadd a b
  rw [hinv, hid] at hc
  omega

end TriDHTT.Obstructions
