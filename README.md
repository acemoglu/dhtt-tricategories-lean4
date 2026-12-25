# TriDHTT: Tricategorical Directed Homotopy Type Theory in Lean 4

In this library, we formalise Gordon–Power–Street (GPS) weak tricategories, Gray-categories, and a dependent Directed Homotopy Type Theory (DHTT) model in pure Lean 4 (`v4.34.1`) without Mathlib or any external dependencies.

All definitions and proofs are constructive: there are no `sorry`s, no custom axioms, and no uses of `Classical.choice`. Every result depends at most on Lean's built-in `propext` and `Quot.sound` (with several core constructions, such as `GrayCategory.toGPSTricategory`, `SigmaGray`, `CosliceGray`, and `Dir-J`, depending only on `propext` or on no axioms at all).

## Overview

The library is organized into four layers across **48 Lean 4 files (~97,200 lines of Lean 4, 49 build jobs)** — 17 core DHTT modules (`16,463` LOC), 29 converse GPS coherence modules (`80,534` LOC), plus root import and audit files (`196` LOC):

### 1. Gray-Categories & Syntactic DHTT
*Modules: `Bidegree`, `Obstructions`, `Strict2Cat`, `GrayCategory`, `Computad`, `SyntacticGray`, `PhaseGray`, `SuperGray`*

- **Gray-categories (`G1`–`G9`):** Strict 2-categories (`Strict2Cat`) and full Gray-categories (`GrayCategory`) with all nine interchanger axioms.
- **Syntactic presentation:** Construction of the syntactic Gray-category $\mathcal{F}_{\mathrm{DHTT}}(\Xi)$ presented by any graded directed 3-computad $\Xi$.
- **Acyclicity & irreversibility (`PhaseGray`):** Grading-enforced strict acyclicity (and weak non-invertibility) in dimensions $k = 1, 2, 3$, with 4-cell conversion collapsing to a groupoid at $k = 4$.
- **Koszul non-degeneracy (`SuperGray`):** A $\mathbb{Z}/2$-graded Koszul sign model proving that on the strictly directed odd 3-computad `dirOddComputad`, both the Gray interchanger $\Sigma_{\beta,\alpha}$ and the induced GPS compositor carry sign $-1 \ne +1$ (`dirOdd_inter_sign`, `dirOdd_no_strict_factorization`), so the tricategory never collapses to a strict 3-category.
- **Design obstructions (`Obstructions`, `DirectedFibration`, `PiGray`):** Machine-checked proofs of five obstructions: `O1`–`O3` (naive quantitative surcharges and polarity floors), `D1` (no left inverses / symmetric transport for positive-degree 1-cells), and `D2` (no even-sign / strict 2-cell interchange representation).

### 2. Weak GPS Tricategories & `Gray → GPS` Embedding
*Modules: `Bicategory`, `Pseudofunctor`, `GPSTricategory`, `GrayToGPS`*

- **2-dimensional infrastructure:** Weak bicategories, pseudofunctors, pseudonatural adjoint equivalences, and modifications.
- **Weak GPS tricategories:** Textbook definition (Gordon–Power–Street 1995; Gurski 2013, Def. 4.1) with weak hom-bicategories, composition/unit pseudofunctors, associator/unitor pseudonatural adjoint equivalences, invertible 3-cell modifications ($\pi, \mu, \lambda, \rho$) with full 2-cell naturality (`pent_nat`, `mu_nat`, `lam_nat`, `rho_nat`), and all five 3-dimensional coherence axioms (`ta1_K5` for Stasheff $K_5$, plus `ta2_leftNorm`, `ta3_midNorm` [Gurski TA2], `ta4_rightNorm`, and `ta5_midRightNorm` [Gurski TA3]).
- **Constructive embedding:** `GrayCategory.toGPSTricategory` and `dhttGPSTricategory Ξ`. For any `GrayCategory`, $\pi, \mu, \lambda, \rho$ are canonical transports while the horizontal compositor $\varphi^2$ carries the non-trivial Gray interchanger $\Sigma^{-1}$.

### 3. Dependent Type Theory over Gray-Categories
*Modules: `DisplayedGray`, `DirectedFibration`, `PiGray`, `InternalPiGray`, `DependentDHTT`*

- **Display-map / pseudo-CwF structure (`DisplayedGray`):** `GrayDisplay`, strict pullback reindexing (`GrayDisplay.pullback`), canonical substitution coherence isomorphisms $A[\mathrm{id}] \cong A$ (`PullbackGray.idIso`) and $A[\sigma \circ \tau] \cong A[\sigma][\tau]` (`PullbackGray.compIso`) commuting with projections, term substitution (`GraySection.subst` with `subst_snd`, `subst_id`, `subst_comp`), context extension into full GPS tricategories (`TotalGray.toGPSTricategory`), dependent $\Sigma$-types (`SigmaGray` with $\beta_1, \beta_2, \eta$), and external `Type`-valued globular hom families (`GlobularHom₁/₂/₃`).
- **Directed opfibrations & `Dir-J` (`DirectedFibration`):** 1-dimensional covariant opfibrations (`CovariantGrayFibration`, closed under weakening, $\Sigma$, and pullback), yielding 1D cocartesian factorization (`dirJ_factor`, `dirJ_beta_id`) and dependent-motive `Dir-J` elimination (`dirJ_dep_elim`, `dirJ_dep_beta`) derived from `factor₁_uniq`.
- **Strict coslice family (`CosliceGray`):** Context-dependent representable family $x : \Gamma \vdash \mathrm{Hom}_1^\Gamma(a, x)$ enforcing exact 1-, 2-, and 3-cell triangle compatibility, with postcomposition 0-cell transport and functorial 2-/3-cell right-whiskering transport (`cosliceTr₂`, `cosliceTr₃`).
- **Dependent products (`PiGray`, `InternalPiGray`):** Both meta-indexed products `GrayPi I B` (exact $\beta/\eta$) and an internal 3-dimensional function space `GrayHom A B` (strict Gray-functors, strict Gray-transformations, $\Sigma$-natural modifications `GrayMod`, perturbations `GrayPert`, all 9 Gray axioms `G1`–`G9`) inducing internal dependent $\Pi$-types `depPiDisplay` ($\Pi(x : A).\, B(x)$ as a `GrayDisplay Γ` and full `GPSTricategory` with `DepPiGray.lam`, `appPt`, exact pointwise `betaPt`, and Koszul non-degeneracy preservation).
- **Context-indexed dependent syntax (`DependentDHTT`):** `Ctx` and `Ty : Ctx → Type 1` with `base`, `pi`, syntactic `coslice`, and dependent `sigmaBase`/`sigmaPi`/`sigmaCoslice` (`dirOddDepSigmaGPS`), alongside semantic internal $\Pi$-type wrappers (`depPiTy`, `depPiGPS`, `dirOddDepPiCosliceGPS`).

> **Note:** 1-cells of `GrayHom A B` are strict Gray-transformations, currying is over $\Gamma \times A$ for non-dependent domains $A : \mathrm{GrayCategory}$, `appPt`/`betaPt` evaluate pointwise at $a : A.\mathrm{Obj}$, and `SemTm` is semantic rather than an inductive term AST.

### 4. Constructive Converse Gordon–Power–Street Coherence (`GPSTricategory ≃ GrayCategory`)
*Modules: `TriDHTT/Coherence/*.lean` (29 modules, 80,534 LOC)*

- **Constructive bicategory strictification (`BicategoryCoherence`, `Biequivalence`):** Path-based strictification `strictifyBicat` (`0` axioms) and constructive two-sided biequivalence `bicatStrictifyEquiv` (`[propext]`).
- **Strictified Gray-category (`IndexedStrict2Cat`, `GPSStrictify`, `GPSStrictifySt`, `GPSStrictifyFinal`):** For any weak GPS tricategory `T`, constructs the semi-strict Gray-category `st T : GrayCategory` (satisfying all 9 Gray axioms `G1`–`G9`) via indexed pseudonatural transformations on strictified representable hom-bicategories.
- **Local biequivalences (`GPSLocalBiequiv*`):** Explicit quasi-inverse hom-pseudofunctors `stToFun` / `stInvFun` and adjoint-equivalence unit/counit modifications assembling `stLocalBiequiv T`.
- **Yoneda trihomomorphism & unconditional coherence (`Trihomomorphism`, `GPSCoherence*`):** Full polymorphic Gray mate-calculus unmating (`gray_unit_coh`, `gray_assoc_coh`) instantiated at `st T` to prove `yoneda_unit_coh` (from `T.ta3_midNorm`) and `yoneda_assoc_coh` (from Stasheff $K_5$, `T.ta1_K5`), yielding unconditional:
  - `TriDHTT.yonedaTrihom (T : GPSTricategory) : Trihomomorphism T (st T).toGPSTricategory`
  - `TriDHTT.gpsCoherence (T : GPSTricategory) : Triequivalence T (st T).toGPSTricategory`
  both depending strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`).

> **Scope disclosures:** All cell carriers are fixed at `Type 0` (small tricategories); `GPSTricategory` assumes all five 3D coherence axioms (`ta1_K5`–`ta5_midRightNorm`, all five proved on `GrayCategory.toGPSTricategory`); and `Triequivalence` follows Gurski (2013, Def. 4.19) constructively via the forward Yoneda trihomomorphism, explicit two-sided local biequivalences, and identity on objects (rather than constructing a global inverse trihomomorphism `st T → T`).

## Building and Checking

```bash
# Build all 49 jobs from scratch (pure Lean 4, no Mathlib)
lake build

# Inspect the exact axiom footprint of every headline theorem (including TriDHTT.gpsCoherence)
lake env lean Audit.lean

# Run the worked examples
lake env lean Examples/LiveDemo.lean
```

## Examples

A self-contained runnable file is provided in [`Examples/LiveDemo.lean`](Examples/LiveDemo.lean).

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
└── Coherence/              29 modules (80,534 LOC): BicategoryCoherence, Biequivalence, Trihomomorphism,
                            GPSStrictify*, GPSLocalBiequiv*, GPSCoherence* -> TriDHTT.yonedaTrihom & TriDHTT.gpsCoherence
```

## Future Work

- **Pseudonatural & Gray-tensor $\Pi$-types:** Upgrade `GrayHom A B` from strict 1-cell transformations to full pseudonatural transformations, and generalize `depPiDisplay` from closed domains `A : GrayCategory` to arbitrary dependent domains `A : GrayDisplay Γ` via Gray-tensor closedness (internalising `PiSection Γ A B`).
- **Inductive term syntax & universal computad recursion:** Add an inductive syntactic term calculus (`Tm Γ A`) with a soundness interpreter into `SemTm`, and formalise the general universal recursion principle for arbitrary target Gray-categories.
- **Universes & directed univalence:** Add universe hierarchies (`Type u`) and a 3-dimensional directed Yoneda / univalence principle for covariant opfibrations.
- **Global inverse trihomomorphism:** Construct a global inverse `Trihomomorphism (st T).toGPSTricategory T` and general triequivalence symmetry/composition without `Classical.choice`.

## License

MIT License — see [`LICENSE`](LICENSE).
