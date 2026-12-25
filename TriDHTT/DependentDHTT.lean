/-
  TriDHTT — Context-Indexed Dependent DHTT Syntax & Tricategorical Soundness
  Ties together:
    - Syntactic DHTT Gray-Categories, PhaseGray Irreversibility, SuperGray Koszul
      Non-Degeneracy, Weak GPS Tricategories (TA1–TA5 + modification naturality),
      and Gray → GPS;
    - Display-map pseudo-CwF with strict pullbacks (`GrayDisplay.pullback`, `idIso`,
      `compIso`, term substitution coherence), dependent Σ-types (`SigmaGray`),
      1D `CovariantGrayFibration` (closed under weakening, Σ, and pullback) with
      dependent-motive `Dir-J` (`dirJ_dep_elim`, `dirJ_dep_beta`), genuinely
      context-dependent strict coslice families `x : Γ ⊢ Hom₁_Γ(a, x)` (`CosliceGray`,
      `cosliceTr₂`/`cosliceTr₃`), and meta-indexed `GrayPi` / `PiSection`;
    - Context-indexed dependent syntax (`Ctx`, `Ty : Ctx → Type 1`) with `base`,
      meta-indexed `pi`, syntactic `coslice`, and genuinely dependent `sigmaBase` /
      `sigmaPi` / `sigmaCoslice` — 100% structural, zero casts, zero induction-recursion;
    - Semantic internal dependent Π-type wrappers (`depPiTy`, `depPiGPS`,
      `dirOddDepPiCosliceGPS`, `soundness_internal_pi_betaPt`, and
      `soundness_internal_pi_nondegeneracy`) via `TriDHTT.InternalPiGray`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.InternalPiGray

namespace TriDHTT.DependentDHTT

/-! ## 1. Context-Indexed Dependent DHTT Syntax (`Ctx`, `Ty : Ctx → Type 1`) -/

/-- DHTT context spine:
  - `nil`: empty context `◇`
  - `base Γ Ξ`: extension by a directed 3-computad `Γ, x : ℱ_DHTT(Ξ)`
  - `pi Γ I B`: extension by a meta-indexed product `Γ, x : Π (i : I), ℱ_DHTT(B i)`
  - `coslice Γ Ξ a`: dependent coslice extension `Γ, x : ℱ_DHTT(Ξ), p : Hom₁(a, x)`. -/
inductive Ctx : Type 1 where
  | nil : Ctx
  | base (Γ : Ctx) (Ξ : GradedComputad3) : Ctx
  | pi (Γ : Ctx) (I : Type) (B : I → GradedComputad3) : Ctx
  | coslice (Γ : Ctx) (Ξ : GradedComputad3) (a : Ξ.Obj0) : Ctx

/-- **Context-Indexed Dependent Type Expressions (`Ty : Ctx → Type 1`):**
  - `base Ξ`: directed 3-computad base type `ℱ_DHTT(Ξ)` in any context `Γ`
  - `pi I B`: meta-indexed product type `Π (i : I), ℱ_DHTT(B i)` in any context `Γ`
  - `coslice a`: genuinely context-dependent representable hom type
    `Γ, x : ℱ_DHTT(Ξ) ⊢ Hom₁(a, x)` depending on the top variable `x`
  - `sigmaBase Ξ B`: genuinely dependent Σ-type `Σ (x : ℱ_DHTT(Ξ)), B x`
  - `sigmaPi I F B`: genuinely dependent Σ-type `Σ (x : Π i, F i), B x`
  - `sigmaCoslice a B`: genuinely dependent Σ-type `Σ (p : Hom₁(a, x)), B x p`. -/
inductive Ty : Ctx → Type 1 where
  | base {Γ : Ctx} (Ξ : GradedComputad3) : Ty Γ
  | pi {Γ : Ctx} (I : Type) (B : I → GradedComputad3) : Ty Γ
  | coslice {Γ : Ctx} {Ξ : GradedComputad3} (a : Ξ.Obj0) : Ty (.base Γ Ξ)
  | sigmaBase {Γ : Ctx} (Ξ : GradedComputad3) (B : Ty (.base Γ Ξ)) : Ty Γ
  | sigmaPi {Γ : Ctx} (I : Type) (F : I → GradedComputad3) (B : Ty (.pi Γ I F)) : Ty Γ
  | sigmaCoslice {Γ : Ctx} {Ξ : GradedComputad3} (a : Ξ.Obj0)
      (B : Ty (.coslice Γ Ξ a)) : Ty (.base Γ Ξ)

/-! ## 2. Structural Tricategorical / Gray-CwF Denotational Semantics -/

/-- Interpret every context `Γ : Ctx` as a genuine `GrayCategory` (100% structural). -/
def interpCtx : Ctx → GrayCategory
  | .nil => GrayCategory.terminal
  | .base Γ Ξ =>
      GrayCategory.prod (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3)
  | .pi Γ I B =>
      GrayCategory.prod (interpCtx Γ)
        (GrayPi I (fun i => dhttGrayCategory (B i).toComputad3))
  | .coslice Γ Ξ a =>
      PullbackGray.grayCategory
        (GrayCategory.prodSnd (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
        (cosliceDisplay (dhttGrayCategory Ξ.toComputad3) a)

/-- Interpret every context-indexed dependent type `A : Ty Γ` as a `GrayDisplay (interpCtx Γ)`
(100% structural, zero casts). -/
def interpTy : (Γ : Ctx) → Ty Γ → GrayDisplay (interpCtx Γ)
  | Γ, .base Ξ =>
      GrayDisplay.weaken (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3)
  | Γ, .pi I B =>
      GrayDisplay.weaken (interpCtx Γ)
        (GrayPi I (fun i => dhttGrayCategory (B i).toComputad3))
  | .base Γ Ξ, .coslice a =>
      GrayDisplay.pullback
        (GrayCategory.prodSnd (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
        (cosliceDisplay (dhttGrayCategory Ξ.toComputad3) a)
  | Γ, .sigmaBase Ξ B =>
      SigmaGray (GrayDisplay.weaken (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
        (interpTy (.base Γ Ξ) B)
  | Γ, .sigmaPi I F B =>
      SigmaGray (GrayDisplay.weaken (interpCtx Γ)
          (GrayPi I (fun i => dhttGrayCategory (F i).toComputad3)))
        (interpTy (.pi Γ I F) B)
  | .base Γ Ξ, .sigmaCoslice a B =>
      SigmaGray (GrayDisplay.pullback
          (GrayCategory.prodSnd (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
          (cosliceDisplay (dhttGrayCategory Ξ.toComputad3) a))
        (interpTy (.coslice Γ Ξ a) B)

/-- **Headline Theorem 1 (Contexts Denote Full Weak GPS Tricategories):**
Every well-formed context `Γ` (including dependent `coslice` extensions) canonically
denotes a full weak Gordon–Power–Street tricategory satisfying `ta1_K5` (Stasheff K₅),
`ta2_leftNorm`, `ta3_midNorm`, `ta4_rightNorm`, and `ta5_midRightNorm`. -/
abbrev interpCtxGPS (Γ : Ctx) : GPSTricategory :=
  (interpCtx Γ).toGPSTricategory

/-- Every context-indexed dependent type `A : Ty Γ` denotes a total space that is a
full weak `GPSTricategory`. -/
abbrev interpTyGPS (Γ : Ctx) (A : Ty Γ) : GPSTricategory :=
  (interpTy Γ A).total.toGPSTricategory

/-- **Covariant Directed Fibration on Context-Indexed Syntactic Types:**
Every type `A : Ty Γ` carries a `CovariantGrayFibration (interpCtx Γ) (interpTy Γ A)`,
including genuinely context-varying postcomposition transport on `Ty.coslice` (via
`CovariantGrayFibration.pullback` of `cosliceFibration`) and dependent composition
on `Ty.sigmaBase` / `Ty.sigmaPi` / `Ty.sigmaCoslice`. -/
def interpFib : (Γ : Ctx) → (A : Ty Γ) →
    CovariantGrayFibration (interpCtx Γ) (interpTy Γ A)
  | Γ, .base Ξ =>
      CovariantGrayFibration.weaken (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3)
  | Γ, .pi I B =>
      CovariantGrayFibration.weaken (interpCtx Γ)
        (GrayPi I (fun i => dhttGrayCategory (B i).toComputad3))
  | .base Γ Ξ, .coslice a =>
      CovariantGrayFibration.pullback
        (GrayCategory.prodSnd (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
        (cosliceFibration (dhttGrayCategory Ξ.toComputad3) a)
  | Γ, .sigmaBase Ξ B =>
      CovariantGrayFibration.sigma
        (CovariantGrayFibration.weaken (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
        (interpFib (.base Γ Ξ) B)
  | Γ, .sigmaPi I F B =>
      CovariantGrayFibration.sigma
        (CovariantGrayFibration.weaken (interpCtx Γ)
          (GrayPi I (fun i => dhttGrayCategory (F i).toComputad3)))
        (interpFib (.pi Γ I F) B)
  | .base Γ Ξ, .sigmaCoslice a B =>
      CovariantGrayFibration.sigma
        (CovariantGrayFibration.pullback
          (GrayCategory.prodSnd (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3))
          (cosliceFibration (dhttGrayCategory Ξ.toComputad3) a))
        (interpFib (.coslice Γ Ξ a) B)

/-! ## 3. Direct Semantic Coslice API (`homFromTy`, `homFromGPS`, `homFromFib`) -/

/-- **Genuinely Context-Dependent Type `x : Γ ⊢ Hom₁_Γ(a, x)`:**
For any context `Γ : GrayCategory` and basepoint `a : Γ.Obj`, the directed coslice
`cosliceDisplay Γ a` has fiber `Γ.Hom₁ a b` over each `b : Γ.Obj` (non-constant!). -/
abbrev homFromTy (Γ : GrayCategory) (a : Γ.Obj) : GrayDisplay Γ :=
  cosliceDisplay Γ a

/-- The extended context `Γ . Hom₁_Γ(a, -)` is a full weak `GPSTricategory`
(satisfying `ta1_K5` through `ta5_midRightNorm`). -/
abbrev homFromGPS (Γ : GrayCategory) (a : Γ.Obj) : GPSTricategory :=
  (CosliceGray Γ a).toGPSTricategory

/-- The genuinely context-dependent coslice type carries a canonical
`CovariantGrayFibration` whose transport `tr₀ f` is directed postcomposition. -/
abbrev homFromFib (Γ : GrayCategory) (a : Γ.Obj) :
    CovariantGrayFibration Γ (homFromTy Γ a) :=
  cosliceFibration Γ a

/-! ## 4. Semantic Term Calculus & Soundness of Σ, Π, and Non-Tautological `Dir-J` -/

/-- Well-typed dependent term `Γ ⊢ t : A` interpreted directly as a Gray-section. -/
abbrev SemTm (Γ : Ctx) (A : Ty Γ) : Type :=
  GraySection (interpCtx Γ) (interpTy Γ A)

/-- **Soundness of Dependent Σ-Introduction and Σ-Elimination (`β₁`, `β₂`, `η`):**
Works for genuinely context-dependent `B : Ty (.base Γ Ξ)` (including `B = .coslice a`). -/
theorem soundness_sigma_beta₁ {Γ : Ctx} {Ξ : GradedComputad3} {B : Ty (.base Γ Ξ)}
    (t : SemTm Γ (.base Ξ))
    (s : DependentSection (interpTy (.base Γ Ξ) B) t) :
    SigmaGray.fst (SigmaGray.pair t s) = t :=
  SigmaGray.beta₁ t s

theorem soundness_sigma_beta₂ {Γ : Ctx} {Ξ : GradedComputad3} {B : Ty (.base Γ Ξ)}
    (t : SemTm Γ (.base Ξ))
    (s : DependentSection (interpTy (.base Γ Ξ) B) t) :
    HEq (SigmaGray.snd (SigmaGray.pair t s)) s :=
  SigmaGray.beta₂ t s

theorem soundness_sigma_eta {Γ : Ctx} {Ξ : GradedComputad3} {B : Ty (.base Γ Ξ)}
    (p : SemTm Γ (.sigmaBase Ξ B)) :
    SigmaGray.pair
      (SigmaGray.fst (A := interpTy Γ (.base Ξ)) (B := interpTy (.base Γ Ξ) B) p)
      (SigmaGray.snd (A := interpTy Γ (.base Ξ)) (B := interpTy (.base Γ Ξ) B) p) = p :=
  SigmaGray.eta (A := interpTy Γ (.base Ξ)) (B := interpTy (.base Γ Ξ) B) p

/-- **Soundness of Meta-Indexed Π-Types (`β`, `η`):** -/
theorem soundness_pi_beta {Γ : Ctx} {I : Type} {B : I → GradedComputad3}
    (F : (i : I) → StrictGrayFunctor (interpCtx Γ) (dhttGrayCategory (B i).toComputad3))
    (i : I) :
    StrictGrayFunctor.comp (GrayPi.eval i) (GrayPi.lam F) = F i :=
  GrayPi.beta F i

theorem soundness_pi_eta {Γ : Ctx} {I : Type} {B : I → GradedComputad3}
    (H : StrictGrayFunctor (interpCtx Γ)
          (GrayPi I (fun i => dhttGrayCategory (B i).toComputad3))) :
    GrayPi.lam (fun i => StrictGrayFunctor.comp (GrayPi.eval i) H) = H :=
  GrayPi.eta H

/-- **Soundness of Curried Section Wrapper (`PiSection`):** -/
theorem soundness_dep_pi_beta {Γ : Ctx} {Ξ : GradedComputad3} {B : Ty (.base Γ Ξ)}
    (b : SemTm (.base Γ Ξ) B) (t : SemTm Γ (.base Ξ)) :
    (PiSection.app (PiSection.lam b) t).toFunctor =
      StrictGrayFunctor.comp b.toFunctor t.toFunctor :=
  PiSection.beta b t

/-- **Soundness of Non-Tautological Directed `Dir-J-β` (Derived from `factor₁_uniq`):**
For every covariant fibration `F` (including `interpFib` and `homFromFib`), factoring
the canonical cocartesian lift `lift₁ f x` yields `A.total.id₁ (F.tr₀ f x).1`. -/
theorem soundness_dirJ_beta_id {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) :
    F.dirJ_factor f x (F.tr₀ f x) (F.lift₁ f x) (F.lift₁_over f x) =
      A.total.id₁ (F.tr₀ f x).1 :=
  F.dirJ_beta_id f x

/-- **Soundness of Dependent-Motive Directed `Dir-J-β`:**
For any dependent motive `P : GrayDisplay A.total` with covariant fibration `FP`,
evaluating `dirJ_dep_elim` on the cocartesian lift `FA.lift₁ f x` computes strictly
to `P.total.id₁ (FP.tr₀ (FA.lift₁ f x) p).1`. -/
theorem soundness_dirJ_dep_beta {Γ : GrayCategory} {A : GrayDisplay Γ}
    {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (p : P.Fiber₀ x.1) :
    FA.dirJ_dep_elim FP f x (FA.tr₀ f x) (FA.lift₁ f x) (FA.lift₁_over f x) p =
      P.total.id₁ (FP.tr₀ (FA.lift₁ f x) p).1 :=
  FA.dirJ_dep_beta FP f x p

/-! ## 5. End-to-End Witnesses on Genuinely Context-Dependent Coslice Tricategories -/

/-- **Syntactic Dependent Σ-Coslice Type `◇ ⊢ Σ (x : ℱ_DHTT(Ξ_dir)), Hom₁(.x0, x)`:**
A genuinely dependent Σ-type built directly in the context-indexed syntax `Ty .nil`. -/
def dirOddDepSigmaTy : Ty .nil :=
  .sigmaBase NonDegeneracy.dirOddComputad (.coslice NonDegeneracy.DirObj.x0)

/-- The interpreted syntactic dependent Σ-coslice type denotes a full weak
`GPSTricategory` satisfying `ta1_K5`–`ta5_midRightNorm`. -/
abbrev dirOddDepSigmaGPS : GPSTricategory :=
  interpTyGPS .nil dirOddDepSigmaTy

/-- The genuinely context-dependent GPS tricategory
`(x : ℱ_DHTT(Ξ_dir)) . Hom₁(.x0, x)`. -/
abbrev dirOddCosliceGPS : GPSTricategory :=
  homFromGPS (dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3) .x0

/-- **Genuine Context-Dependent Transport Witness:**
In `x : ℱ_DHTT(Ξ_dir) ⊢ Hom₁(.x0, x)`, transporting the basepoint `⟨.x0, id₁ .x0⟩`
along the irreversible directed 1-cell `f : .x0 → .x1` lands in the fiber over `.x1`
with strictly positive bidegree `⟨1, 0⟩ ≠ ⟨0, 0⟩` (proving non-trivial, context-varying
fiber transport). -/
theorem soundness_coslice_transport_nontrivial :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let F := homFromFib G .x0
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    let f : G.Hom₁ .x0 .x1 := Path1.single NonDegeneracy.DirGen1.f
    (NonDegeneracy.dirOddComputad.degFunctor.map₁ (F.tr₀ f x0_base).1.2).1 = ⟨1, 0⟩ :=
  rfl

/-- **Non-Trivial 3-Cell Coslice Transport Witness (Koszul Sign `-1`):**
Transporting the Gray interchanger `Σ_{dirBeta, dirAlpha}` via `cosliceTr₃` at
`x0_base = ⟨.x0, id₁ .x0⟩` preserves its non-trivial Koszul sign `-1` (`true`). -/
theorem soundness_coslice_tr3_nontrivial :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let x0_base : (homFromTy G .x0).Fiber₀ .x0 := ⟨⟨.x0, G.id₁ .x0⟩, rfl⟩
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      (cosliceTr₃ G .x0 (G.inter NonDegeneracy.dirBeta NonDegeneracy.dirAlpha) x0_base)) = true :=
  NonDegeneracy.dirOdd_inter_sign

/-- **Non-Degeneracy of Interpreted Base Context `◇ . ℱ_DHTT(Ξ_dir)`:**
Inside the interpreted single-variable base context `interpCtx (.base .nil dirOddComputad)`,
the interchanger `Σ_{β,α}` on lifted directed 2-cells projects via `prodSnd` to Koszul
sign `-1` (`true`). -/
theorem soundness_dependent_nondegeneracy :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let ctxG := interpCtx (.base .nil NonDegeneracy.dirOddComputad)
    let f : ctxG.Hom₁ ⟨(), .x0⟩ ⟨(), .x1⟩ := ⟨(), Path1.single NonDegeneracy.DirGen1.f⟩
    let f' : ctxG.Hom₁ ⟨(), .x0⟩ ⟨(), .x1⟩ := ⟨(), Path1.single NonDegeneracy.DirGen1.f'⟩
    let g : ctxG.Hom₁ ⟨(), .x1⟩ ⟨(), .x2⟩ := ⟨(), Path1.single NonDegeneracy.DirGen1.g⟩
    let g' : ctxG.Hom₁ ⟨(), .x1⟩ ⟨(), .x2⟩ := ⟨(), Path1.single NonDegeneracy.DirGen1.g'⟩
    let α : ctxG.Hom₂ f f' := ⟨(), NonDegeneracy.dirAlpha⟩
    let β : ctxG.Hom₂ g g' := ⟨(), NonDegeneracy.dirBeta⟩
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      ((GrayCategory.prodSnd GrayCategory.terminal G).map₃ (ctxG.inter β α))) = true :=
  NonDegeneracy.dirOdd_inter_sign

/-! ## 6. Semantic Internal Dependent Π-Types (`depPiTy`, `depPiGPS`, Soundness) -/

/-- **Semantic Internal Dependent Π-Type Formation (`Γ ⊢ Π (x : ℱ_DHTT(Ξ)), B(x)`):**
Interprets any context-dependent type `B : Ty (.base Γ Ξ)` as a representable
display family `GrayDisplay (interpCtx Γ)` via `depPiDisplay` (using strict 1-cell
transformations and Cartesian-product currying). -/
abbrev depPiTy {Γ : Ctx} (Ξ : GradedComputad3) (B : Ty (.base Γ Ξ)) :
    GrayDisplay (interpCtx Γ) :=
  depPiDisplay (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3) (interpTy (.base Γ Ξ) B)

/-- Every semantic internal dependent Π-type `Γ ⊢ Π (x : ℱ_DHTT(Ξ)), B(x)` denotes a
total space that is a full weak `GPSTricategory` (satisfying `ta1_K5`–`ta5_midRightNorm`). -/
abbrev depPiGPS {Γ : Ctx} (Ξ : GradedComputad3) (B : Ty (.base Γ Ξ)) : GPSTricategory :=
  (depPiTy Ξ B).total.toGPSTricategory

/-- **End-to-End Witness: Semantic Internal Dependent Π-Coslice GPS Tricategory**
`◇ ⊢ Π (x : ℱ_DHTT(Ξ_dir)), Hom₁(.x0, x)` is a genuine representable `GrayDisplay ◇`
whose total space is a full weak `GPSTricategory`. -/
abbrev dirOddDepPiCosliceGPS : GPSTricategory :=
  depPiGPS (Γ := .nil) NonDegeneracy.dirOddComputad (.coslice NonDegeneracy.DirObj.x0)

/-- **Soundness of Internal Dependent Π-β (`DepPiGray.betaPt`):**
Evaluating `DepPiGray.lam b` at any point `a : Ξ.Obj0` computes strictly to
`b ∘ ⟨id Γ, const a⟩`. -/
theorem soundness_internal_pi_betaPt {Γ : Ctx} {Ξ : GradedComputad3} {B : Ty (.base Γ Ξ)}
    (b : SemTm (.base Γ Ξ) B) (a : Ξ.Obj0) :
    (DepPiGray.appPt (DepPiGray.lam b) a).toFunctor =
      StrictGrayFunctor.comp b.toFunctor
        (GrayHom.sliceRight (interpCtx Γ) (dhttGrayCategory Ξ.toComputad3) a) :=
  DepPiGray.betaPt b a

/-- **Koszul Non-Degeneracy (`-1 ≠ +1`) of the Internal Hom `GrayHom G G`:**
Inside the internal hom `GrayHom G G` over `G = ℱ_DHTT(Ξ_dir)`, the Gray interchanger
preserves the non-trivial Koszul sign `-1` (`true`) under `evalPt .x0`.
(See also `depPi_preserves_nondegeneracy` for `depPiDisplay` on weakened families.) -/
theorem soundness_internal_pi_nondegeneracy :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let H := GrayHom G G
    let C := GrayHom.constFun G G
    let f : H.Hom₁ (C.map₀ .x0) (C.map₀ .x1) := C.map₁ (Path1.single NonDegeneracy.DirGen1.f)
    let f' : H.Hom₁ (C.map₀ .x0) (C.map₀ .x1) := C.map₁ (Path1.single NonDegeneracy.DirGen1.f')
    let g : H.Hom₁ (C.map₀ .x1) (C.map₀ .x2) := C.map₁ (Path1.single NonDegeneracy.DirGen1.g)
    let g' : H.Hom₁ (C.map₀ .x1) (C.map₀ .x2) := C.map₁ (Path1.single NonDegeneracy.DirGen1.g')
    let α : H.Hom₂ f f' := C.map₂ NonDegeneracy.dirAlpha
    let β : H.Hom₂ g g' := C.map₂ NonDegeneracy.dirBeta
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      ((GrayHom.evalPt NonDegeneracy.DirObj.x0).map₃ (H.inter β α))) = true :=
  grayHom_preserves_nondegeneracy
    (dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3) NonDegeneracy.DirObj.x0

end TriDHTT.DependentDHTT
