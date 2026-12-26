# TriDHTT: Tricategorical Directed Homotopy Type Theory in Lean 4

In this library, we formalise Gordon–Power–Street (GPS) weak tricategories, Gray-categories, and a dependent Directed Homotopy Type Theory (DHTT) model in pure Lean 4 (`v4.34.1`) without Mathlib or any external dependencies.

Everything in the library is constructive. There are no `sorry`s, no custom axioms, and no `Classical.choice`. Every theorem depends at most on Lean's built-in `propext` and `Quot.sound`, and several core constructions (`GrayCategory.toGPSTricategory`, `SigmaGray`, `CosliceGray`, and `Dir-J`) depend only on `propext` or on no axioms at all.

## Architecture and Modules

The codebase is split into five layers across 49 Lean 4 files (~99,600 lines of code, 50 build jobs): 17 core DHTT modules (`16,463` LOC), 29 converse GPS coherence modules (`80,534` LOC), 1 Baez–Dolan delooping application module (`2,439` LOC), plus root import and audit files (`205` LOC).

### 1. Gray-Categories and Syntactic DHTT
*Modules: `Bidegree`, `Obstructions`, `Strict2Cat`, `GrayCategory`, `Computad`, `SyntacticGray`, `PhaseGray`, `SuperGray`*

This layer builds strict 2-categories (`Strict2Cat`) and full Gray-categories (`GrayCategory`) satisfying all nine interchanger axioms (`G1`–`G9`). From there, `SyntacticGray` constructs the syntactic Gray-category $\mathcal{F}_{\mathrm{DHTT}}(\Xi)$ presented by any graded directed 3-computad $\Xi$.

`PhaseGray` uses grading to enforce strict acyclicity and weak non-invertibility in dimensions $k = 1, 2, 3$, while 4-cell conversion collapses to a groupoid at $k = 4$. To prove the tricategory does not collapse to a strict 3-category, `SuperGray` defines a $\mathbb{Z}/2$-graded Koszul sign model on the strictly directed odd 3-computad `dirOddComputad`. Both the Gray interchanger $\Sigma_{\beta,\alpha}$ and the induced GPS compositor carry sign $-1 \ne +1$ (`dirOdd_inter_sign`, `dirOdd_no_strict_factorization`).

The library also includes machine-checked proofs of five design obstructions across `Obstructions`, `DirectedFibration`, and `PiGray`:
- `O1`–`O3` rule out naive quantitative surcharges and polarity floors.
- `D1` rules out left inverses and symmetric transport for positive-degree 1-cells.
- `D2` rules out even-sign or strict 2-cell interchange representations.

### 2. Weak GPS Tricategories and the `Gray → GPS` Embedding
*Modules: `Bicategory`, `Pseudofunctor`, `GPSTricategory`, `GrayToGPS`*

`Bicategory` and `Pseudofunctor` provide the 2-dimensional foundation: weak bicategories, pseudofunctors, pseudonatural adjoint equivalences, and modifications.

`GPSTricategory` implements the textbook definition of a weak GPS tricategory (Gordon–Power–Street 1995; Gurski 2013, Def. 4.1). It includes weak hom-bicategories, composition and unit pseudofunctors, associator and unitor pseudonatural adjoint equivalences, and invertible 3-cell modifications ($\pi, \mu, \lambda, \rho$) with full 2-cell naturality (`pent_nat`, `mu_nat`, `lam_nat`, `rho_nat`). All five 3-dimensional coherence axioms are included: `ta1_K5` for Stasheff $K_5$, `ta2_leftNorm`, `ta3_midNorm` (Gurski TA2), `ta4_rightNorm`, and `ta5_midRightNorm` (Gurski TA3).

`GrayToGPS` provides the constructive embedding via `GrayCategory.toGPSTricategory` and `dhttGPSTricategory Ξ`. For any `GrayCategory`, $\pi, \mu, \lambda, \rho$ are canonical transports, while the horizontal compositor $\varphi^2$ carries the non-trivial Gray interchanger $\Sigma^{-1}$.

### 3. Dependent Type Theory over Gray-Categories
*Modules: `DisplayedGray`, `DirectedFibration`, `PiGray`, `InternalPiGray`, `DependentDHTT`*

`DisplayedGray` sets up the display-map / pseudo-CwF structure: `GrayDisplay`, strict pullback reindexing (`GrayDisplay.pullback`), and canonical substitution coherence isomorphisms $A[\mathrm{id}] \cong A$ (`PullbackGray.idIso`) and $A[\sigma \circ \tau] \cong A[\sigma][\tau]$ (`PullbackGray.compIso`) commuting with projections. It also handles term substitution (`GraySection.subst` with `subst_snd`, `subst_id`, `subst_comp`), context extension into full GPS tricategories (`TotalGray.toGPSTricategory`), dependent $\Sigma$-types (`SigmaGray` with $\beta_1, \beta_2, \eta$), and external `Type`-valued globular hom families (`GlobularHom₁/₂/₃`).

`DirectedFibration` defines 1-dimensional covariant opfibrations (`CovariantGrayFibration`), which are closed under weakening, $\Sigma$, and pullback. These yield 1D cocartesian factorization (`dirJ_factor`, `dirJ_beta_id`) and dependent-motive `Dir-J` elimination (`dirJ_dep_elim`, `dirJ_dep_beta`) derived from `factor₁_uniq`. The same module defines `CosliceGray`, the context-dependent representable family $x : \Gamma \vdash \mathrm{Hom}_1^\Gamma(a, x)$, enforcing exact 1-, 2-, and 3-cell triangle compatibility with postcomposition 0-cell transport and functorial 2-/3-cell right-whiskering transport (`cosliceTr₂`, `cosliceTr₃`).

`PiGray` and `InternalPiGray` handle dependent products. `GrayPi I B` gives meta-indexed products with exact $\beta/\eta$. `GrayHom A B` constructs an internal 3-dimensional function space (strict Gray-functors, strict Gray-transformations, $\Sigma$-natural modifications `GrayMod`, perturbations `GrayPert`, and all 9 Gray axioms `G1`–`G9`), which induces internal dependent $\Pi$-types `depPiDisplay` ($\Pi(x : A).\, B(x)$ as a `GrayDisplay Γ` and full `GPSTricategory` with `DepPiGray.lam`, `appPt`, exact pointwise `betaPt`, and Koszul non-degeneracy preservation).

`DependentDHTT` ties this into context-indexed dependent syntax (`Ctx` and `Ty : Ctx → Type 1`) with `base`, `pi`, syntactic `coslice`, and dependent `sigmaBase`/`sigmaPi`/`sigmaCoslice` (`dirOddDepSigmaGPS`), along with semantic internal $\Pi$-type wrappers (`depPiTy`, `depPiGPS`, `dirOddDepPiCosliceGPS`).

> **Note:** 1-cells of `GrayHom A B` are strict Gray-transformations, currying is over $\Gamma \times A$ for non-dependent domains $A : \mathrm{GrayCategory}$, `appPt`/`betaPt` evaluate pointwise at $a : A.\mathrm{Obj}$, and `SemTm` is semantic rather than an inductive term AST.

### 4. Constructive Converse Gordon–Power–Street Coherence (`GPSTricategory ≃ GrayCategory`)
*Modules: `TriDHTT/Coherence/*.lean` (29 modules, 80,534 LOC)*

The coherence proof starts with path-based bicategory strictification in `BicategoryCoherence` and `Biequivalence`: `strictifyBicat` uses 0 axioms, and the constructive two-sided biequivalence `bicatStrictifyEquiv` uses only `[propext]`.

Next, `IndexedStrict2Cat`, `GPSStrictify`, `GPSStrictifySt`, and `GPSStrictifyFinal` take any weak GPS tricategory `T` and build the semi-strict Gray-category `st T : GrayCategory` (satisfying `G1`–`G9`) via indexed pseudonatural transformations on strictified representable hom-bicategories. The `GPSLocalBiequiv*` modules then construct explicit quasi-inverse hom-pseudofunctors (`stToFun` / `stInvFun`) and adjoint-equivalence unit/counit modifications to assemble `stLocalBiequiv T`.

Finally, `Trihomomorphism` and `GPSCoherence*` carry out polymorphic Gray mate-calculus unmating (`gray_unit_coh`, `gray_assoc_coh`) instantiated at `st T` to prove `yoneda_unit_coh` (from `T.ta3_midNorm`) and `yoneda_assoc_coh` (from Stasheff $K_5$, `T.ta1_K5`). This gives two unconditional results depending strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`):
- `TriDHTT.yonedaTrihom (T : GPSTricategory) : Trihomomorphism T (st T).toGPSTricategory`
- `TriDHTT.gpsCoherence (T : GPSTricategory) : Triequivalence T (st T).toGPSTricategory`

> **Scope disclosures:** All cell carriers are fixed at `Type 0` (small tricategories). `GPSTricategory` assumes all five 3D coherence axioms (`ta1_K5`–`ta5_midRightNorm`, all five proved on `GrayCategory.toGPSTricategory`). `Triequivalence` follows Gurski (2013, Def. 4.19) constructively via the forward Yoneda trihomomorphism, explicit two-sided local biequivalences, and identity on objects, rather than constructing a global inverse trihomomorphism `st T → T`.

### 5. Baez–Dolan Periodic Table ($n = 3$): Delooping and Braided Monoidal Emergence
*Module: `TriDHTT/Frontier/BaezDolanDelooping.lean` (2,439 LOC)*

Using `gpsCoherence`, `oneObj_strictifies_to_grayMonoid` shows that every 1-object weak GPS tricategory (weak monoidal bicategory) constructively strictifies to a 1-object `GrayCategory` (Gray-monoid).

For any weak `GPSTricategory T` and basepoint `pt : T.Obj` (and in particular every 1-object, 1-1-cell weak GPS tricategory on all of its 2- and 3-cells), the double loop category $\Omega^2(T, \mathrm{pt})$ constructively forms a full `BraidedMonoidalCat` (`grayLoop2Braided`, `gpsLoop2Braided`, `oneObjOne1Cell_braided`). It satisfies Mac Lane's pentagon, triangle, and both weak Joyal–Street hexagon identities, with the braiding pulled back from the Gray interchanger `(st T).inter` via `TriDHTT.gpsCoherence T`.

To confirm this is genuine non-symmetric braiding rather than symmetric collapse, `BraidPhase.braidPhaseGray` provides an explicit 1-object, 1-1-cell $\mathbb{Z}$-phase Gray-category proving $\Sigma_{1,1} \neq \Sigma^{-1}_{1,1}$ ($1 \neq -1$) and `¬ IsSymmetric` (`braidPhase_inter_ne_inv`, `braidPhase_not_symmetric`).

## Building and Checking

```bash
# Build all 50 jobs from scratch (pure Lean 4, no Mathlib)
lake build

# Inspect the exact axiom footprint of every headline theorem (including TriDHTT.gpsCoherence)
lake env lean Audit.lean

# Run the worked examples
lake env lean Examples/LiveDemo.lean
```

## Examples

All snippets below are runnable in [`Examples/LiveDemo.lean`](Examples/LiveDemo.lean).

### Context-dependent coslice family as a weak GPS tricategory

```lean
import TriDHTT

open TriDHTT
open TriDHTT.DependentDHTT
open TriDHTT.NonDegeneracy

def demoCosliceGPS : GPSTricategory := dirOddCosliceGPS

#check @demoCosliceGPS.ta1_K5           -- Stasheff K₅ associahedron
#check @demoCosliceGPS.ta2_leftNorm     -- Outer-left normalization (I, h, g, f)
#check @demoCosliceGPS.ta3_midNorm      -- Middle-left normalization (h, I, g, f) [Gurski TA2]
#check @demoCosliceGPS.ta4_rightNorm    -- Outer-right normalization (h, g, f, I)
#check @demoCosliceGPS.ta5_midRightNorm -- Middle-right normalization (h, g, I, f) [Gurski TA3]
```

### Directed transport and `Dir-J` computation

```lean
theorem demo_coslice_transport :
    let G := dhttGrayCategory dirOddComputad.toComputad3
    let F := homFromFib G .x0
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    let f : G.Hom₁ .x0 .x1 := Path1.single DirGen1.f
    (dirOddComputad.degFunctor.map₁ (F.tr₀ f x0_base).1.2).1 = ⟨1, 0⟩ :=
  soundness_coslice_transport_nontrivial

theorem demo_coslice_dirJ_beta :
    let G := dhttGrayCategory dirOddComputad.toComputad3
    let F := homFromFib G .x0
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    let f : G.Hom₁ .x0 .x1 := Path1.single DirGen1.f
    F.dirJ_factor f x0_base (F.tr₀ f x0_base) (F.lift₁ f x0_base) (F.lift₁_over f x0_base) =
      (CosliceGray G .x0).id₁ (F.tr₀ f x0_base).1 :=
  soundness_dirJ_beta_id _ _ _
```

### Irreversibility and Koszul non-degeneracy

```lean
theorem demo_f_has_no_inverse
    (g : (dhttGrayCategory dirOddComputad.toComputad3).Hom₁ .x1 .x0)
    (h : (dhttGrayCategory dirOddComputad.toComputad3).comp₁ g (Path1.single DirGen1.f) =
         (dhttGrayCategory dirOddComputad.toComputad3).id₁ .x0) : False :=
  obstruction_D1_no_symmetric_transport dirOddComputad
    (Path1.single DirGen1.f) (by decide) g h

theorem demo_inter_is_minus_one :
    SuperGray.sign (dirOddComputad.superFunctor.map₃
      ((dhttGrayCategory dirOddComputad.toComputad3).inter dirBeta dirAlpha)) = true :=
  dirOdd_inter_sign
```

### Constructive Converse GPS Coherence on concrete DHTT tricategories

```lean
def demoGPSCoherence (T : GPSTricategory) :
    Triequivalence T (st T).toGPSTricategory :=
  gpsCoherence T

def demoDepSigmaStrictified :
    Triequivalence dirOddDepSigmaGPS (st dirOddDepSigmaGPS).toGPSTricategory :=
  gpsCoherence dirOddDepSigmaGPS
```

### Baez–Dolan ($n = 3$) Delooping: Braided Monoidal Emergence from Weak GPS Tricategories

```lean
open TriDHTT.Frontier

-- Every weak GPS tricategory at any basepoint yields a constructive BraidedMonoidalCat
-- satisfying Mac Lane pentagon, triangle, and both weak hexagon identities:
def demoBraided (T : GPSTricategory) (pt : T.Obj) : BraidedMonoidalCat :=
  gpsLoop2Braided T pt

-- Non-symmetric witness: double braiding has phase 2 ≠ 0 (genuine braiding, not symmetry)
example : ¬ (grayLoop2BraidedWeak BraidPhase.braidPhaseGray ()).IsSymmetric :=
  BraidPhase.braidPhase_not_symmetric
```

## Repository Layout

```text
TriDHTT/
├── Bidegree.lean           Quantitative bidegree monoid and polarity shift
├── Obstructions.lean       Grading obstructions O1–O3
├── Strict2Cat.lean         Strict 2-categories and eqToHom₂ calculus
├── GrayCategory.lean       Gray-categories (G1–G9) and Gray-functors (`GrayFunctor`)
├── Computad.lean           Graded directed 3-computads and globular syntax
├── SyntacticGray.lean      Syntactic Gray-category ℱ_DHTT(Ξ) presented by a 3-computad
├── PhaseGray.lean          Acyclicity / irreversibility for k = 1, 2, 3 and groupoid collapse at k = 4
├── SuperGray.lean          Koszul sign model (-1 ≠ +1) and non-degeneracy
├── Bicategory.lean         Weak bicategories and coherence
├── Pseudofunctor.lean      Pseudofunctors, pseudonatural adjoint equivalences, modifications
├── GPSTricategory.lean     Weak GPS tricategories (π/μ/λ/ρ naturality and TA1–TA5)
├── GrayToGPS.lean          Constructive Gray → GPS embedding and dhttGPSTricategory
├── DisplayedGray.lean      StrictGrayFunctor, GrayDisplay, pullback/subst + idIso/compIso, Σ-types, GlobularHom
├── DirectedFibration.lean  Obstruction D1, CovariantGrayFibration, dependent Dir-J, strict CosliceGray + tr₂/tr₃
├── PiGray.lean             Obstruction D2, meta-indexed GrayPi, PiSection wrapper, SigmaNatMod spec
├── InternalPiGray.lean     Internal 3D hom GrayHom A B (GrayMod/GrayPert), depPiDisplay (Π(x:A). B x), betaPt
├── DependentDHTT.lean      Context-indexed dependent syntax (Ctx, Ty : Ctx → Type 1), GPS semantics & soundness
├── Coherence/              29 modules (80,534 LOC): BicategoryCoherence, Biequivalence, Trihomomorphism,
│                           GPSStrictify*, GPSLocalBiequiv*, GPSCoherence* -> TriDHTT.yonedaTrihom & TriDHTT.gpsCoherence
└── Frontier/
    └── BaezDolanDelooping.lean  Baez–Dolan n = 3 delooping: GPS -> BraidedMonoidalCat (both hexagons) + non-symmetric witness
```

## Future Work

- Upgrade `GrayHom A B` from strict 1-cell transformations to full pseudonatural transformations, and generalize `depPiDisplay` from closed domains `A : GrayCategory` to arbitrary dependent domains `A : GrayDisplay Γ` via Gray-tensor closedness (internalising `PiSection Γ A B`).
- Add an inductive syntactic term calculus (`Tm Γ A`) with a soundness interpreter into `SemTm`, and formalize the general universal recursion principle for arbitrary target Gray-categories.
- Add universe hierarchies (`Type u`) and a 3-dimensional directed Yoneda / univalence principle for covariant opfibrations.
- Construct a global inverse `Trihomomorphism (st T).toGPSTricategory T` and general triequivalence symmetry and composition without `Classical.choice`.

## Acknowledgments

This formalisation was developed with AI assistance using Google Gemini in Antigravity alongside iterative Lean 4 proof engineering. All definitions, proofs, and axiom footprints are independently checked by the Lean 4 kernel with zero `sorry` and zero `Classical.choice`.

## License

MIT License. See [`LICENSE`](LICENSE).
