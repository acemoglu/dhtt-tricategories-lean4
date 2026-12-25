/-
  Executable Usage Examples for `dhtt-tricategories-lean4`
  Run via:
      lake env lean Examples/LiveDemo.lean
  Demonstrates:
    1. A genuinely context-dependent type family `x : ℱ_DHTT(Ξ_dir) ⊢ Hom₁(.x0, x)`
       (`CosliceGray`) whose extended context is a full weak GPS Tricategory
       satisfying TA1 (K₅), TA2, TA3 (Gurski TA2), TA4, and TA5 (Gurski TA3).
    2. Non-tautological directed `Dir-J` derived from cocartesian uniqueness
       (`dirJ_beta_id`) and genuine non-trivial fiber transport (`⟨1, 0⟩ ≠ ⟨0, 0⟩`).
    3. Directed 1-cell irreversibility (`f : x0 → x1` has no inverse).
    4. Koszul non-degeneracy (`-1 ≠ +1`) of the 3-cell interchanger.
    5. Meta-indexed Π-type GPS tricategory (`GrayPi`) with exact β-reduction.
-/
import TriDHTT

open TriDHTT
open TriDHTT.DependentDHTT
open TriDHTT.NonDegeneracy

/-! ## Example 1: Genuinely Context-Dependent Coslice → Full Weak GPS Tricategory -/

/-- The genuinely context-dependent type `x : ℱ_DHTT(Ξ_dir) ⊢ Hom₁(.x0, x)`
whose fiber over `b` is `Hom₁(.x0, b)`, yielding a full weak GPS tricategory. -/
def demoCosliceGPS : GPSTricategory := dirOddCosliceGPS

-- Verify all five 3-dimensional GPS coherence axioms on `demoCosliceGPS`:
#check @demoCosliceGPS.ta1_K5           -- Stasheff K₅ associahedron
#check @demoCosliceGPS.ta2_leftNorm     -- Outer-left normalization (I, h, g, f)
#check @demoCosliceGPS.ta3_midNorm      -- Middle-left normalization (h, I, g, f) [Gurski TA2]
#check @demoCosliceGPS.ta4_rightNorm    -- Outer-right normalization (h, g, f, I)
#check @demoCosliceGPS.ta5_midRightNorm -- Middle-right normalization (h, g, I, f) [Gurski TA3]

/-! ## Example 2: Non-Tautological `Dir-J` & Context-Varying Fiber Transport -/

/-- Transporting `⟨.x0, id₁ .x0⟩` along `f : .x0 → .x1` genuinely moves it into the
fiber over `.x1` with bidegree `⟨1, 0⟩ ≠ ⟨0, 0⟩`. -/
theorem demo_coslice_transport :
    let G := dhttGrayCategory dirOddComputad.toComputad3
    let F := homFromFib G .x0
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    let f : G.Hom₁ .x0 .x1 := Path1.single DirGen1.f
    (dirOddComputad.degFunctor.map₁ (F.tr₀ f x0_base).1.2).1 = ⟨1, 0⟩ :=
  soundness_coslice_transport_nontrivial

/-- Non-tautological `Dir-J-β` derived from `factor₁_uniq` on the coslice fibration: -/
theorem demo_coslice_dirJ_beta :
    let G := dhttGrayCategory dirOddComputad.toComputad3
    let F := homFromFib G .x0
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    let f : G.Hom₁ .x0 .x1 := Path1.single DirGen1.f
    F.dirJ_factor f x0_base (F.tr₀ f x0_base) (F.lift₁ f x0_base) (F.lift₁_over f x0_base) =
      (CosliceGray G .x0).id₁ (F.tr₀ f x0_base).1 :=
  soundness_dirJ_beta_id _ _ _

/-! ## Example 3: Concrete Directed Irreversibility (`f : x0 → x1` has no inverse) -/

theorem demo_f_has_no_inverse
    (g : (dhttGrayCategory dirOddComputad.toComputad3).Hom₁ .x1 .x0)
    (h : (dhttGrayCategory dirOddComputad.toComputad3).comp₁ g (Path1.single DirGen1.f) =
         (dhttGrayCategory dirOddComputad.toComputad3).id₁ .x0) : False :=
  obstruction_D1_no_symmetric_transport dirOddComputad
    (Path1.single DirGen1.f) (by decide) g h

/-! ## Example 4: Koszul Non-Degeneracy (`-1 ≠ +1`) -/

theorem demo_inter_is_minus_one :
    SuperGray.sign (dirOddComputad.superFunctor.map₃
      ((dhttGrayCategory dirOddComputad.toComputad3).inter dirBeta dirAlpha)) = true :=
  dirOdd_inter_sign

/-! ## Example 5: Meta-Indexed Π-Type GPS Tricategory & Exact β-Reduction -/

def demoPiGPS : GPSTricategory :=
  GrayPi.toGPSTricategory Bool (fun _ => dhttGrayCategory dirOddComputad.toComputad3)

theorem demo_pi_beta_true :
    StrictGrayFunctor.comp (GrayPi.eval true)
      (GrayPi.lam (fun (_ : Bool) =>
        StrictGrayFunctor.id (dhttGrayCategory dirOddComputad.toComputad3))) =
    StrictGrayFunctor.id (dhttGrayCategory dirOddComputad.toComputad3) :=
  GrayPi.beta _ true
