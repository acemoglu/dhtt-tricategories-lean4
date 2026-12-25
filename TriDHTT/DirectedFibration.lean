/-
  TriDHTT — Covariant Directed Gray-Fibrations, Cocartesian `Dir-J`, & Strict Coslice
  Formalises:
    1. Obstruction D1: Positive-bidegree 1-cells admit no left inverse, ruling out
       symmetric HoTT transport equivalences on representable families.
    2. `CovariantGrayFibration`: 1-dimensional Grothendieck opfibration (cocartesian
       lifting `lift₁` and unique factorization `factor₁`) over any `GrayCategory Γ`,
       plus `HigherCovariantFibration` extending it with vertical `tr₂`/`tr₃` maps.
    3. Cocartesian directed factorization (`dirJ_factor`, `dirJ_uniq`, `dirJ_beta_id`,
       `dirJ_elim_factor`) derived from `factor₁_uniq`.
    4. Closure under weakening (`weaken`) and Σ-types (`sigma`), and the genuinely
       context-dependent strict coslice family `CosliceGray Γ a` with `cosliceFibration`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.DisplayedGray
import TriDHTT.PhaseGray

namespace TriDHTT

/-! ## 1. Formal Obstruction D1: Directed Irreversibility vs. Symmetric Transport -/

/-- **Obstruction D1 (No Symmetric Transport along Irreversible 1-Cells):**
If a 1-cell `f : Γ.Hom₁ a b` in `dhttGrayCategory Ξ.toComputad3` has strictly
positive bidegree mass, then no `g : Γ.Hom₁ b a` can satisfy `comp₁ g f = id₁ a`
(left inverse), ruling out symmetric HoTT transport equivalences. -/
theorem obstruction_D1_no_symmetric_transport
    (Ξ : GradedComputad3) {a b : Ξ.Obj0}
    (f : (dhttGrayCategory Ξ.toComputad3).Hom₁ a b)
    (hpos : 0 < (Ξ.degFunctor.map₁ f).1.pos + (Ξ.degFunctor.map₁ f).1.neg)
    (g : (dhttGrayCategory Ξ.toComputad3).Hom₁ b a)
    (hinv : (dhttGrayCategory Ξ.toComputad3).comp₁ g f =
            (dhttGrayCategory Ξ.toComputad3).id₁ a) : False := by
  have h1 := congrArg (fun x => (Ξ.degFunctor.map₁ x).1) hinv
  have hmc := congrArg Subtype.val (Ξ.degFunctor.map_comp₁ g f)
  have hmi := congrArg Subtype.val (Ξ.degFunctor.map_id₁ a)
  rw [hmc, hmi] at h1
  have hp : (Ξ.degFunctor.map₁ g).1.pos + (Ξ.degFunctor.map₁ f).1.pos = 0 :=
    congrArg Bidegree.pos h1
  have hn : (Ξ.degFunctor.map₁ g).1.neg + (Ξ.degFunctor.map₁ f).1.neg = 0 :=
    congrArg Bidegree.neg h1
  omega

/-! ## 2. Covariant Directed Gray-Fibrations (`CovariantGrayFibration`) -/

/-- A **1-Dimensional Covariant Directed Gray-Fibration** (Grothendieck opfibration)
on a display family `A : GrayDisplay Γ`: every 1-cell `f : a → b` in `Γ` covariantly
transports `x : A.Fiber₀ a` to `tr₀ f x : A.Fiber₀ b` via a cocartesian 1-cell
`lift₁ f x` satisfying universal factorization (`factor₁`, `factor₁_uniq`).
(Optional vertical 2- and 3-cell transport maps `tr₂`, `tr₃` live in `HigherCovariantFibration`.) -/
structure CovariantGrayFibration (Γ : GrayCategory) (A : GrayDisplay Γ) where
  /-- Covariant 0-cell transport `f_* x` in `A.Fiber₀ b`. -/
  tr₀ : ∀ {a b : Γ.Obj}, Γ.Hom₁ a b → A.Fiber₀ a → A.Fiber₀ b
  /-- Cocartesian 1-cell lift `x → f_* x` in `A.total` lying over `f`. -/
  lift₁ : ∀ {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a),
    A.total.Hom₁ x.1 (tr₀ f x).1
  /-- `lift₁ f x` projects onto `f` in `Γ`. -/
  lift₁_over : ∀ {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a),
    HEq (A.proj.map₁ (lift₁ f x)) f
  /-- Universal cocartesian factoring of 1-cells over `Γ.comp₁ g f`. -/
  factor₁ : ∀ {a b c : Γ.Obj} (g : Γ.Hom₁ b c) (f : Γ.Hom₁ a b)
    (x : A.Fiber₀ a) (z : A.Fiber₀ c)
    (h : A.total.Hom₁ x.1 z.1),
    HEq (A.proj.map₁ h) (Γ.comp₁ g f) →
    A.total.Hom₁ (tr₀ f x).1 z.1
  /-- Factored 1-cell lies over `g`. -/
  factor₁_over : ∀ {a b c : Γ.Obj} (g : Γ.Hom₁ b c) (f : Γ.Hom₁ a b)
    (x : A.Fiber₀ a) (z : A.Fiber₀ c)
    (h : A.total.Hom₁ x.1 z.1) (hh : HEq (A.proj.map₁ h) (Γ.comp₁ g f)),
    HEq (A.proj.map₁ (factor₁ g f x z h hh)) g
  /-- Cocartesian factorization equation: `factor₁ ∘ lift₁ = h`. -/
  factor₁_comp : ∀ {a b c : Γ.Obj} (g : Γ.Hom₁ b c) (f : Γ.Hom₁ a b)
    (x : A.Fiber₀ a) (z : A.Fiber₀ c)
    (h : A.total.Hom₁ x.1 z.1) (hh : HEq (A.proj.map₁ h) (Γ.comp₁ g f)),
    A.total.comp₁ (factor₁ g f x z h hh) (lift₁ f x) = h
  /-- Uniqueness of the cocartesian factoring. -/
  factor₁_uniq : ∀ {a b c : Γ.Obj} (g : Γ.Hom₁ b c) (f : Γ.Hom₁ a b)
    (x : A.Fiber₀ a) (z : A.Fiber₀ c)
    (h : A.total.Hom₁ x.1 z.1) (hh : HEq (A.proj.map₁ h) (Γ.comp₁ g f))
    (k : A.total.Hom₁ (tr₀ f x).1 z.1),
    HEq (A.proj.map₁ k) g →
    A.total.comp₁ k (lift₁ f x) = h →
    k = factor₁ g f x z h hh

/-- **Higher Covariant Directed Fibration:** extends a `CovariantGrayFibration`
with explicit functorial covariant 2-cell (`tr₂`) and 3-cell (`tr₃`) vertical transport. -/
structure HigherCovariantFibration (Γ : GrayCategory) (A : GrayDisplay Γ)
    extends CovariantGrayFibration Γ A where
  /-- Covariant 2-cell transport `tr₂ α x : tr₀ f x → tr₀ g x` over `Γ.id₁ b`. -/
  tr₂ : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b}, Γ.Hom₂ f g → (x : A.Fiber₀ a) →
    A.total.Hom₁ (tr₀ f x).1 (tr₀ g x).1
  tr₂_over : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b} (α : Γ.Hom₂ f g) (x : A.Fiber₀ a),
    HEq (A.proj.map₁ (tr₂ α x)) (Γ.id₁ b)
  /-- 2-cell transport preserves identity 2-cells. -/
  tr₂_id : ∀ {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a),
    tr₂ ((Γ.hom a b).id₁ f) x = A.total.id₁ (tr₀ f x).1
  /-- 2-cell transport preserves vertical composition of 2-cells. -/
  tr₂_vcomp : ∀ {a b : Γ.Obj} {f g h : Γ.Hom₁ a b}
    (β : Γ.Hom₂ g h) (α : Γ.Hom₂ f g) (x : A.Fiber₀ a),
    tr₂ ((Γ.hom a b).comp₁ β α) x = A.total.comp₁ (tr₂ β x) (tr₂ α x)
  /-- Covariant 3-cell transport `tr₃ Φ x : tr₂ α x ⇒ tr₂ β x`. -/
  tr₃ : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b} {α β : Γ.Hom₂ f g},
    Γ.Hom₃ α β → (x : A.Fiber₀ a) → A.total.Hom₂ (tr₂ α x) (tr₂ β x)
  tr₃_over : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b} {α β : Γ.Hom₂ f g}
    (Φ : Γ.Hom₃ α β) (x : A.Fiber₀ a),
    HEq (A.proj.map₂ (tr₃ Φ x)) ((Γ.hom b b).id₁ (Γ.id₁ b))
  /-- 3-cell transport preserves identity 3-cells. -/
  tr₃_id : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b} (α : Γ.Hom₂ f g) (x : A.Fiber₀ a),
    tr₃ ((Γ.hom a b).id₂ α) x = (A.total.hom (tr₀ f x).1 (tr₀ g x).1).id₁ (tr₂ α x)
  /-- 3-cell transport preserves vertical composition of 3-cells. -/
  tr₃_vcomp : ∀ {a b : Γ.Obj} {f g : Γ.Hom₁ a b} {α β γ : Γ.Hom₂ f g}
    (Ψ : Γ.Hom₃ β γ) (Φ : Γ.Hom₃ α β) (x : A.Fiber₀ a),
    tr₃ ((Γ.hom a b).vcomp Ψ Φ) x =
      (A.total.hom (tr₀ f x).1 (tr₀ g x).1).comp₁ (tr₃ Ψ x) (tr₃ Φ x)

namespace CovariantGrayFibration

/-! ## 3. Non-Tautological Directed `Dir-J` Derived from Cocartesian Universality -/

/-- **1-Dimensional Cocartesian Opfibration Factorization (`dirJ_factor`):**
Given any 1-dimensional `CovariantGrayFibration F`, basepoint `(a, x)`, target `(b, y)`,
and any 1-cell `h : x → y` in `A.total` lying over `f : a → b`, `dirJ_factor`
produces the unique vertical 1-cell `v : f_* x → y` over `Γ.id₁ b` factoring
`h` through `lift₁ f x`. Derived directly from `F.factor₁` and `Γ.id_comp₁`. -/
def dirJ_factor {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f) :
    A.total.Hom₁ (F.tr₀ f x).1 y.1 :=
  F.factor₁ (Γ.id₁ b) f x y h (hh.trans (heq_of_eq (Γ.id_comp₁ f).symm))

/-- `dirJ_factor` lies vertically over `Γ.id₁ b`. -/
theorem dirJ_factor_over {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f) :
    HEq (A.proj.map₁ (F.dirJ_factor f x y h hh)) (Γ.id₁ b) :=
  F.factor₁_over (Γ.id₁ b) f x y h (hh.trans (heq_of_eq (Γ.id_comp₁ f).symm))

/-- **Directed `Dir-J` Factorization Equation:** `dirJ_factor h ∘ lift₁ f x = h`. -/
theorem dirJ_comp {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f) :
    A.total.comp₁ (F.dirJ_factor f x y h hh) (F.lift₁ f x) = h :=
  F.factor₁_comp (Γ.id₁ b) f x y h (hh.trans (heq_of_eq (Γ.id_comp₁ f).symm))

/-- **Directed `Dir-J` Uniqueness (η-law):** Any vertical 1-cell `v : f_* x → y`
over `Γ.id₁ b` satisfying `v ∘ lift₁ f x = h` equals `dirJ_factor`. -/
theorem dirJ_uniq {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f)
    (v : A.total.Hom₁ (F.tr₀ f x).1 y.1)
    (hv_over : HEq (A.proj.map₁ v) (Γ.id₁ b))
    (hv_comp : A.total.comp₁ v (F.lift₁ f x) = h) :
    v = F.dirJ_factor f x y h hh :=
  F.factor₁_uniq (Γ.id₁ b) f x y h (hh.trans (heq_of_eq (Γ.id_comp₁ f).symm)) v hv_over hv_comp

private theorem id₁_heq_of_eq {G : GrayCategory} {a b : G.Obj} (h : a = b) :
    HEq (G.id₁ a) (G.id₁ b) := by
  cases h; exact HEq.rfl

/-- **Non-Tautological Directed `Dir-J-β` Computation Rule:**
Applying `dirJ_factor` to the canonical cocartesian lift `lift₁ f x` itself
computes to the identity 1-cell `A.total.id₁ (F.tr₀ f x).1` — genuinely derived
from `F.factor₁_uniq`, `A.total.id_comp₁`, and `A.proj.map_id₁`! -/
theorem dirJ_beta_id {Γ : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) {a b : Γ.Obj}
    (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) :
    F.dirJ_factor f x (F.tr₀ f x) (F.lift₁ f x) (F.lift₁_over f x) =
      A.total.id₁ (F.tr₀ f x).1 := by
  symm
  apply F.dirJ_uniq f x (F.tr₀ f x) (F.lift₁ f x) (F.lift₁_over f x)
  · have h1 : A.proj.map₁ (A.total.id₁ (F.tr₀ f x).1) = Γ.id₁ (A.proj.map₀ (F.tr₀ f x).1) :=
      A.proj.map_id₁ (F.tr₀ f x).1
    exact (heq_of_eq h1).trans (id₁_heq_of_eq (F.tr₀ f x).2)
  · exact A.total.id_comp₁ (F.lift₁ f x)

/-- **Functorial Directed Elimination (`dirJ_elim`):**
For any strict Gray-functor `M : A.total → C`, every morphism `h : x → y` over `f`
factors in `C` through `M(lift₁ f x)` via `M(dirJ_factor h)`. -/
theorem dirJ_elim_factor {Γ C : GrayCategory} {A : GrayDisplay Γ}
    (F : CovariantGrayFibration Γ A) (M : StrictGrayFunctor A.total C)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f) :
    M.map₁ h = C.comp₁ (M.map₁ (F.dirJ_factor f x y h hh)) (M.map₁ (F.lift₁ f x)) := by
  rw [← M.map_comp₁, F.dirJ_comp f x y h hh]

/-- **Dependent-Motive Directed `Dir-J` Eliminator (`dirJ_dep_elim`):**
Given a dependent motive `P : GrayDisplay A.total` equipped with a covariant
fibration `FP : CovariantGrayFibration A.total P`, any morphism `h : x → y` over `f`
in `A.total`, and a basepoint witness `p : P.Fiber₀ x.1`, `dirJ_dep_elim` produces
the unique morphism `(FP.tr₀ (FA.lift₁ f x) p).1 → (FP.tr₀ h p).1` in `P.total`
lying over `FA.dirJ_factor f x y h hh` that factors `FP.lift₁ h p` through
`FP.lift₁ (FA.lift₁ f x) p`. -/
def dirJ_dep_elim {Γ : GrayCategory} {A : GrayDisplay Γ} {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f)
    (p : P.Fiber₀ x.1) :
    P.total.Hom₁ (FP.tr₀ (FA.lift₁ f x) p).1 (FP.tr₀ h p).1 :=
  FP.factor₁ (FA.dirJ_factor f x y h hh) (FA.lift₁ f x) p (FP.tr₀ h p)
    (FP.lift₁ h p)
    ((FP.lift₁_over h p).trans (heq_of_eq (FA.dirJ_comp f x y h hh).symm))

/-- `dirJ_dep_elim` lies in `P.total` over `FA.dirJ_factor f x y h hh`. -/
theorem dirJ_dep_over {Γ : GrayCategory} {A : GrayDisplay Γ} {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f)
    (p : P.Fiber₀ x.1) :
    HEq (P.proj.map₁ (dirJ_dep_elim FA FP f x y h hh p)) (FA.dirJ_factor f x y h hh) :=
  FP.factor₁_over (FA.dirJ_factor f x y h hh) (FA.lift₁ f x) p (FP.tr₀ h p)
    (FP.lift₁ h p)
    ((FP.lift₁_over h p).trans (heq_of_eq (FA.dirJ_comp f x y h hh).symm))

/-- **Dependent `Dir-J` Factorization Equation:**
`dirJ_dep_elim ∘ FP.lift₁ (FA.lift₁ f x) p = FP.lift₁ h p`. -/
theorem dirJ_dep_comp {Γ : GrayCategory} {A : GrayDisplay Γ} {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f)
    (p : P.Fiber₀ x.1) :
    P.total.comp₁ (dirJ_dep_elim FA FP f x y h hh p) (FP.lift₁ (FA.lift₁ f x) p) =
      FP.lift₁ h p :=
  FP.factor₁_comp (FA.dirJ_factor f x y h hh) (FA.lift₁ f x) p (FP.tr₀ h p)
    (FP.lift₁ h p)
    ((FP.lift₁_over h p).trans (heq_of_eq (FA.dirJ_comp f x y h hh).symm))

/-- **Dependent `Dir-J` Uniqueness (η-law):** any morphism in `P.total` lying over
`FA.dirJ_factor f x y h hh` that factors `FP.lift₁ h p` through `FP.lift₁ (FA.lift₁ f x) p`
equals `dirJ_dep_elim`. -/
theorem dirJ_dep_uniq {Γ : GrayCategory} {A : GrayDisplay Γ} {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (y : A.Fiber₀ b)
    (h : A.total.Hom₁ x.1 y.1) (hh : HEq (A.proj.map₁ h) f)
    (p : P.Fiber₀ x.1)
    (k : P.total.Hom₁ (FP.tr₀ (FA.lift₁ f x) p).1 (FP.tr₀ h p).1)
    (hk_over : HEq (P.proj.map₁ k) (FA.dirJ_factor f x y h hh))
    (hk_comp : P.total.comp₁ k (FP.lift₁ (FA.lift₁ f x) p) = FP.lift₁ h p) :
    k = dirJ_dep_elim FA FP f x y h hh p :=
  FP.factor₁_uniq (FA.dirJ_factor f x y h hh) (FA.lift₁ f x) p (FP.tr₀ h p)
    (FP.lift₁ h p)
    ((FP.lift₁_over h p).trans (heq_of_eq (FA.dirJ_comp f x y h hh).symm))
    k hk_over hk_comp

/-- **Non-Tautological Dependent `Dir-J-β` Computation Rule:**
Evaluating `dirJ_dep_elim` on the canonical cocartesian lift `h = FA.lift₁ f x`
computes strictly to `P.total.id₁ (FP.tr₀ (FA.lift₁ f x) p).1`, derived from
`FP.factor₁_uniq`, `FA.dirJ_beta_id`, and `P.proj.map_id₁`. -/
theorem dirJ_dep_beta {Γ : GrayCategory} {A : GrayDisplay Γ} {P : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A) (FP : CovariantGrayFibration A.total P)
    {a b : Γ.Obj} (f : Γ.Hom₁ a b) (x : A.Fiber₀ a) (p : P.Fiber₀ x.1) :
    dirJ_dep_elim FA FP f x (FA.tr₀ f x) (FA.lift₁ f x) (FA.lift₁_over f x) p =
      P.total.id₁ (FP.tr₀ (FA.lift₁ f x) p).1 := by
  symm
  apply dirJ_dep_uniq FA FP f x (FA.tr₀ f x) (FA.lift₁ f x) (FA.lift₁_over f x) p
  · have h1 := P.proj.map_id₁ (FP.tr₀ (FA.lift₁ f x) p).1
    have h2 := id₁_heq_of_eq (FP.tr₀ (FA.lift₁ f x) p).2
    have h3 := heq_of_eq (FA.dirJ_beta_id f x).symm
    exact (heq_of_eq h1).trans (h2.trans h3)
  · exact P.total.id_comp₁ (FP.lift₁ (FA.lift₁ f x) p)

/-! ## 4. Canonical Closure under Weakening and Σ-Types -/

/-- **Weakening Fibration:** Every weakened type `GrayDisplay.weaken Γ B` carries
a canonical `CovariantGrayFibration` with trivial fiber transport `u ↦ u`. -/
def weaken (Γ B : GrayCategory) :
    CovariantGrayFibration Γ (GrayDisplay.weaken Γ B) where
  tr₀ {_ b} _ x := ⟨⟨b, x.1.2⟩, rfl⟩
  lift₁ {_ _} f x := ⟨by cases x with | mk p hp => dsimp only at hp ⊢; cases hp; exact f, B.id₁ x.1.2⟩
  lift₁_over {_ _} f x := by
    cases x with | mk p hp =>
    dsimp only at hp ⊢
    cases hp
    exact HEq.rfl
  factor₁ {_ _ _} g f x z h hh := ⟨by
    cases x with | mk px hx =>
    cases z with | mk pz hz =>
    dsimp only at hx hz ⊢
    cases hx; cases hz
    exact g, h.2⟩
  factor₁_over {_ _ _} g f x z h hh := by
    cases x with | mk px hx =>
    cases z with | mk pz hz =>
    dsimp only at hx hz ⊢
    cases hx; cases hz
    exact HEq.rfl
  factor₁_comp {_ _ _} g f x z h hh := by
    cases x with | mk px hx =>
    cases z with | mk pz hz =>
    dsimp only at hx hz hh ⊢
    cases hx; cases hz
    have h1 : h.1 = Γ.comp₁ g f := eq_of_heq hh
    apply sigma_ext
    · exact h1.symm
    · exact heq_of_eq (B.comp₁_id h.2)
  factor₁_uniq {_ _ _} g f x z h hh k hk hcomp := by
    cases x with | mk px hx =>
    cases z with | mk pz hz =>
    dsimp only at hx hz hh hk hcomp ⊢
    cases hx; cases hz
    have hk1 : k.1 = g := eq_of_heq hk
    have hk2 : B.comp₁ k.2 (B.id₁ px.2) = h.2 := by
      have := congrArg Sigma.snd hcomp
      exact this
    rw [B.comp₁_id] at hk2
    exact sigma_ext hk1 (heq_of_eq hk2)

/-- Higher covariant fibration on any weakened type `GrayDisplay.weaken Γ B`,
satisfying all 2-cell and 3-cell functoriality laws. -/
def weakenHigher (Γ B : GrayCategory) :
    HigherCovariantFibration Γ (GrayDisplay.weaken Γ B) where
  toCovariantGrayFibration := weaken Γ B
  tr₂ {_ _ _ _} _ x := ⟨Γ.id₁ _, B.id₁ x.1.2⟩
  tr₂_over {_ _ _ _} _ _ := HEq.rfl
  tr₂_id {_ _} _ _ := rfl
  tr₂_vcomp {_ _ _ _ _} _ _ x :=
    sigma_ext (Γ.id_comp₁ (Γ.id₁ _)).symm (heq_of_eq (B.id_comp₁ (B.id₁ x.1.2)).symm)
  tr₃ {_ _ _ _ _ _} _ x := ⟨(Γ.hom _ _).id₁ (Γ.id₁ _), (B.hom _ _).id₁ (B.id₁ x.1.2)⟩
  tr₃_over {_ _ _ _ _ _} _ _ := HEq.rfl
  tr₃_id {_ _ _ _} _ _ := rfl
  tr₃_vcomp {_ _ _ _ _ _ _} _ _ _ :=
    sigma_ext ((Γ.hom _ _).id_comp₁ _).symm (heq_of_eq ((B.hom _ _).id_comp₁ _).symm)

private theorem map₁_heq_right {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a b b' : G.Obj} (hb : b = b') {p : G.Hom₁ a b} {q : G.Hom₁ a b'}
    (hpq : HEq p q) : HEq (F.map₁ p) (F.map₁ q) := by
  cases hb; cases eq_of_heq hpq; exact HEq.rfl

private theorem map₁_heq_left {G H : GrayCategory} (F : StrictGrayFunctor G H)
    {a a' b : G.Obj} (ha : a = a') {p : G.Hom₁ a b} {q : G.Hom₁ a' b}
    (hpq : HEq p q) : HEq (F.map₁ p) (F.map₁ q) := by
  cases ha; cases eq_of_heq hpq; exact HEq.rfl

private theorem heq_of_comp₁_eq {G : GrayCategory} {a b b' c : G.Obj}
    (hb : b = b') {k : G.Hom₁ b c} {f : G.Hom₁ a b} {f' : G.Hom₁ a b'}
    (hf : HEq f f') {h : G.Hom₁ a c}
    (hcomp : G.comp₁ k f = h) :
    ∃ (k' : G.Hom₁ b' c), HEq k k' ∧ G.comp₁ k' f' = h := by
  cases hb; cases eq_of_heq hf
  exact ⟨k, HEq.rfl, hcomp⟩

/-- **Σ-Type Fibration Closure:** If `A` is a `CovariantGrayFibration Γ` and `B` is
a `CovariantGrayFibration A.total`, then `SigmaGray A B` is a `CovariantGrayFibration Γ`
(cocartesian lifts compose strictly!). -/
def sigma {Γ : GrayCategory} {A : GrayDisplay Γ} {B : GrayDisplay A.total}
    (FA : CovariantGrayFibration Γ A)
    (FB : CovariantGrayFibration A.total B) :
    CovariantGrayFibration Γ (SigmaGray A B) where
  tr₀ {_ _} f x :=
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let liftA := FA.lift₁ f ax
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    let by_ := FB.tr₀ liftA bx
    ⟨by_.1, by
      change A.proj.map₀ (B.proj.map₀ by_.1) = _
      rw [by_.2]
      exact (FA.tr₀ f ax).2⟩
  lift₁ {_ _} f x :=
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let liftA := FA.lift₁ f ax
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    FB.lift₁ liftA bx
  lift₁_over {_ _} f x := by
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let liftA := FA.lift₁ f ax
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    have hB : HEq (B.proj.map₁ (FB.lift₁ liftA bx)) liftA := FB.lift₁_over liftA bx
    have hA : HEq (A.proj.map₁ liftA) f := FA.lift₁_over f ax
    change HEq (A.proj.map₁ (B.proj.map₁ (FB.lift₁ liftA bx))) f
    have hB' : HEq (A.proj.map₁ (B.proj.map₁ (FB.lift₁ liftA bx))) (A.proj.map₁ liftA) :=
      map₁_heq_right A.proj (FB.tr₀ liftA bx).2 hB
    exact hB'.trans hA
  factor₁ {_ _ _} g f x z h hh :=
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let az : A.Fiber₀ _ := ⟨B.proj.map₀ z.1, z.2⟩
    let hA : A.total.Hom₁ ax.1 az.1 := B.proj.map₁ h
    let hhA : HEq (A.proj.map₁ hA) (Γ.comp₁ g f) := hh
    let kA := FA.factor₁ g f ax az hA hhA
    let hcompA : A.total.comp₁ kA (FA.lift₁ f ax) = hA := FA.factor₁_comp g f ax az hA hhA
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    let bz : B.Fiber₀ az.1 := ⟨z.1, rfl⟩
    FB.factor₁ kA (FA.lift₁ f ax) bx bz h (heq_of_eq hcompA.symm)
  factor₁_over {_ _ _} g f x z h hh := by
    dsimp only
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let az : A.Fiber₀ _ := ⟨B.proj.map₀ z.1, z.2⟩
    let hA : A.total.Hom₁ ax.1 az.1 := B.proj.map₁ h
    let kA := FA.factor₁ g f ax az hA hh
    let hcompA : A.total.comp₁ kA (FA.lift₁ f ax) = hA := FA.factor₁_comp g f ax az hA hh
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    let bz : B.Fiber₀ az.1 := ⟨z.1, rfl⟩
    have hB := FB.factor₁_over kA (FA.lift₁ f ax) bx bz h (heq_of_eq hcompA.symm)
    have hA' := FA.factor₁_over g f ax az hA hh
    change HEq (A.proj.map₁ (B.proj.map₁ (FB.factor₁ kA (FA.lift₁ f ax) bx bz h (heq_of_eq hcompA.symm)))) g
    have hB' : HEq (A.proj.map₁ (B.proj.map₁ (FB.factor₁ kA (FA.lift₁ f ax) bx bz h (heq_of_eq hcompA.symm))))
        (A.proj.map₁ kA) :=
      map₁_heq_left A.proj (FB.tr₀ (FA.lift₁ f ax) bx).2 hB
    exact hB'.trans hA'
  factor₁_comp {_ _ _} g f x z h hh := by
    dsimp only
    exact FB.factor₁_comp _ _ ⟨x.1, rfl⟩ ⟨z.1, rfl⟩ h _
  factor₁_uniq {_ _ _} g f x z h hh k hk hcomp := by
    dsimp only
    let ax : A.Fiber₀ _ := ⟨B.proj.map₀ x.1, x.2⟩
    let az : A.Fiber₀ _ := ⟨B.proj.map₀ z.1, z.2⟩
    let hA : A.total.Hom₁ ax.1 az.1 := B.proj.map₁ h
    let kA := FA.factor₁ g f ax az hA hh
    let hcompA : A.total.comp₁ kA (FA.lift₁ f ax) = hA := FA.factor₁_comp g f ax az hA hh
    let bx : B.Fiber₀ ax.1 := ⟨x.1, rfl⟩
    let bz : B.Fiber₀ az.1 := ⟨z.1, rfl⟩
    have hBcomp := congrArg B.proj.map₁ hcomp
    rw [B.proj.map_comp₁] at hBcomp
    have hBlift : HEq (B.proj.map₁ (FB.lift₁ (FA.lift₁ f ax) bx)) (FA.lift₁ f ax) :=
      FB.lift₁_over (FA.lift₁ f ax) bx
    have ⟨k', hk'heq, hk'comp⟩ :=
      heq_of_comp₁_eq (FB.tr₀ (FA.lift₁ f ax) bx).2 hBlift hBcomp
    have hk'over : HEq (A.proj.map₁ k') g :=
      (map₁_heq_left A.proj (FB.tr₀ (FA.lift₁ f ax) bx).2 hk'heq).symm.trans hk
    have hk'eq : k' = kA := FA.factor₁_uniq g f ax az hA hh k' hk'over hk'comp
    have hBk_eq : HEq (B.proj.map₁ k) kA := hk'heq.trans (heq_of_eq hk'eq)
    exact FB.factor₁_uniq kA (FA.lift₁ f ax) bx bz h (heq_of_eq hcompA.symm) k hBk_eq hcomp

/-- **Pullback Stability of Covariant Gray-Fibrations (`CovariantGrayFibration.pullback`):**
Reindexing any `CovariantGrayFibration Γ A` along a strict Gray-functor
`σ : StrictGrayFunctor Δ Γ` yields a `CovariantGrayFibration Δ (A.pullback σ)`. -/
def pullback {Δ Γ : GrayCategory} {A : GrayDisplay Γ}
    (σ : StrictGrayFunctor Δ Γ) (FA : CovariantGrayFibration Γ A) :
    CovariantGrayFibration Δ (A.pullback σ) where
  tr₀ {_ d₂} f x :=
    match x with
    | ⟨⟨(_, a), hx⟩, rfl⟩ =>
      let a' := FA.tr₀ (σ.map₁ f) ⟨a, hx.symm⟩
      ⟨⟨(d₂, a'.1), a'.2.symm⟩, rfl⟩
  lift₁ {_ _} f x :=
    match x with
    | ⟨⟨(_, a), hx⟩, rfl⟩ =>
      ⟨(f, FA.lift₁ (σ.map₁ f) ⟨a, hx.symm⟩),
        (FA.lift₁_over (σ.map₁ f) ⟨a, hx.symm⟩).symm⟩
  lift₁_over {_ _} _ x :=
    match x with
    | ⟨⟨(_, _), _⟩, rfl⟩ => HEq.rfl
  factor₁ {_ _ _} g f x z h hh :=
    match x, z, h, hh with
    | ⟨⟨(_, a), hx⟩, rfl⟩, ⟨⟨(_, c), hz⟩, rfl⟩, ⟨(h1, h2), hcomm⟩, hh =>
      let h1eq : h1 = Δ.comp₁ g f := eq_of_heq hh
      have hh2 : HEq (A.proj.map₁ h2) (Γ.comp₁ (σ.map₁ g) (σ.map₁ f)) :=
        hcomm.symm.trans
          ((heq_of_eq (congrArg σ.map₁ h1eq)).trans (heq_of_eq (σ.map_comp₁ g f)))
      let k2 := FA.factor₁ (σ.map₁ g) (σ.map₁ f) ⟨a, hx.symm⟩ ⟨c, hz.symm⟩ h2 hh2
      ⟨(g, k2),
        (FA.factor₁_over (σ.map₁ g) (σ.map₁ f) ⟨a, hx.symm⟩ ⟨c, hz.symm⟩ h2 hh2).symm⟩
  factor₁_over {_ _ _} _ _ x z h hh :=
    match x, z, h, hh with
    | ⟨⟨(_, _), _⟩, rfl⟩, ⟨⟨(_, _), _⟩, rfl⟩, ⟨(_, _), _⟩, _ => HEq.rfl
  factor₁_comp {_ _ _} g f x z h hh :=
    match x, z, h, hh with
    | ⟨⟨(_, a), hx⟩, rfl⟩, ⟨⟨(_, c), hz⟩, rfl⟩, ⟨(_, h2), _⟩, hh =>
      Subtype.ext (Prod.ext (eq_of_heq hh).symm
        (FA.factor₁_comp (σ.map₁ g) (σ.map₁ f) ⟨a, hx.symm⟩ ⟨c, hz.symm⟩ h2 _))
  factor₁_uniq {_ _ _} g f x z h hh k hk hcomp :=
    match x, z, h, hh, k, hk, hcomp with
    | ⟨⟨(_, a), hx⟩, rfl⟩, ⟨⟨(_, c), hz⟩, rfl⟩, ⟨(_, h2), _⟩, _, ⟨(k1, k2), kcomm⟩, hk, hcomp =>
      have hk1 : k1 = g := eq_of_heq hk
      have hk2_over : HEq (A.proj.map₁ k2) (σ.map₁ g) :=
        kcomm.symm.trans (heq_of_eq (congrArg σ.map₁ hk1))
      have hk2_comp : A.total.comp₁ k2 (FA.lift₁ (σ.map₁ f) ⟨a, hx.symm⟩) = h2 :=
        congrArg (fun p => p.1.2) hcomp
      Subtype.ext (Prod.ext hk1
        (FA.factor₁_uniq (σ.map₁ g) (σ.map₁ f) ⟨a, hx.symm⟩ ⟨c, hz.symm⟩ h2 _ k2 hk2_over hk2_comp))

end CovariantGrayFibration

/-! ## 5. Genuine Context-Dependent Type Family: Directed Coslice `x : Γ ⊢ Hom₁_Γ(a, x)` -/

private theorem gray_eqToHom₂_comp (Γ : GrayCategory) {a b : Γ.Obj} {f g h : Γ.Hom₁ a b}
    (h1 : f = g) (h2 : g = h) :
    (Γ.hom a b).comp₁ (Γ.eqToHom₂ h2) (Γ.eqToHom₂ h1) = Γ.eqToHom₂ (h1.trans h2) := by
  cases h1; cases h2; exact (Γ.hom a b).id_comp₁ _

private theorem gray_whiskerL₂_eqToHom₂ (Γ : GrayCategory) {a b c : Γ.Obj}
    (g : Γ.Hom₁ b c) {f₁ f₂ : Γ.Hom₁ a b} (h : f₁ = f₂) :
    Γ.whiskerL₂ g (Γ.eqToHom₂ h) = Γ.eqToHom₂ (congrArg (Γ.comp₁ g) h) := by
  cases h; exact Γ.whiskerL₂_id g f₁

private theorem gray_whiskerR₂_eqToHom₂ (Γ : GrayCategory) {a b c : Γ.Obj}
    {g₁ g₂ : Γ.Hom₁ b c} (h : g₁ = g₂) (f : Γ.Hom₁ a b) :
    Γ.whiskerR₂ (Γ.eqToHom₂ h) f = Γ.eqToHom₂ (congrArg (fun k => Γ.comp₁ k f) h) := by
  cases h; exact Γ.whiskerR₂_id g₁ f

private theorem gray_whiskerR₂_congr (Γ : GrayCategory) {a b c : Γ.Obj}
    {g₁ g₂ : Γ.Hom₁ b c} (β : Γ.Hom₂ g₁ g₂) {f₁ f₂ : Γ.Hom₁ a b} (hf : f₁ = f₂)
    {h : Γ.comp₁ g₁ f₂ = Γ.comp₁ g₂ f₂}
    (hβ : Γ.whiskerR₂ β f₂ = Γ.eqToHom₂ h) :
    Γ.whiskerR₂ β f₁ = Γ.eqToHom₂ (by cases hf; exact h) := by
  cases hf; exact hβ

private theorem gray_whiskerR₃_congr (Γ : GrayCategory) {a b c : Γ.Obj}
    {g₁ g₂ : Γ.Hom₁ b c} {β₁ β₂ : Γ.Hom₂ g₁ g₂} (Ψ : Γ.Hom₃ β₁ β₂)
    {f₁ f₂ : Γ.Hom₁ a b} (hf : f₁ = f₂)
    {h : Γ.whiskerR₂ β₁ f₂ = Γ.whiskerR₂ β₂ f₂}
    (hΨ : Γ.whiskerR₃ Ψ f₂ = (Γ.hom a c).eqToHom₂ h) :
    ∃ h', Γ.whiskerR₃ Ψ f₁ = (Γ.hom a c).eqToHom₂ h' := by
  cases hf; exact ⟨h, hΨ⟩

private theorem s2c_vcomp_eqToHom₂_cancel_left (K : Strict2Cat) {a b : K.Obj}
    {α β γ : K.Hom a b} {Φ : K.Hom2 α β} (h1 : β = γ) (h2 : α = γ)
    (heq : K.vcomp (K.eqToHom₂ h1) Φ = K.eqToHom₂ h2) :
    Φ = K.eqToHom₂ (h2.trans h1.symm) := by
  cases h1; cases h2
  change K.vcomp (K.id₂ α) Φ = K.id₂ α at heq
  rw [K.id_vcomp] at heq
  exact heq

private theorem s2c_eqToHom₂_vcomp (K : Strict2Cat) {a b : K.Obj} {α β γ : K.Hom a b}
    (h1 : α = β) (h2 : β = γ) :
    K.vcomp (K.eqToHom₂ h2) (K.eqToHom₂ h1) = K.eqToHom₂ (h1.trans h2) := by
  cases h1; cases h2; exact K.id_vcomp _

private theorem s2c_eqToHom₂_hcomp (K : Strict2Cat) {a b c : K.Obj}
    {β₁ β₂ : K.Hom b c} {α₁ α₂ : K.Hom a b} (hβ : β₁ = β₂) (hα : α₁ = α₂) :
    K.hcomp (K.eqToHom₂ hβ) (K.eqToHom₂ hα) =
    K.eqToHom₂ (by cases hβ; cases hα; rfl) := by
  cases hβ; cases hα; exact K.hcomp_id β₁ α₁

private theorem s2c_whiskerL_eqToHom₂ (K : Strict2Cat) {a b c : K.Obj}
    (q : K.Hom b c) {α₁ α₂ : K.Hom a b} (h : α₁ = α₂) :
    K.whiskerL q (K.eqToHom₂ h) = K.eqToHom₂ (congrArg (K.comp₁ q) h) := by
  cases h; exact K.hcomp_id q α₁

private theorem s2c_whiskerR_eqToHom₂ (K : Strict2Cat) {a b c : K.Obj}
    {β₁ β₂ : K.Hom b c} (h : β₁ = β₂) (p : K.Hom a b) :
    K.whiskerR (K.eqToHom₂ h) p = K.eqToHom₂ (congrArg (fun k => K.comp₁ k p) h) := by
  cases h; exact K.hcomp_id β₁ p

private theorem gray_whiskerL₃_eqToHom₂ (Γ : GrayCategory) {a b c : Γ.Obj}
    (g : Γ.Hom₁ b c) {f₁ f₂ : Γ.Hom₁ a b} {α₁ α₂ : Γ.Hom₂ f₁ f₂} (h : α₁ = α₂) :
    Γ.whiskerL₃ g ((Γ.hom a b).eqToHom₂ h) =
    (Γ.hom a c).eqToHom₂ (congrArg (Γ.whiskerL₂ g) h) := by
  cases h; exact Γ.whiskerL₃_id g α₁

private theorem gray_whiskerR₃_eqToHom₂ (Γ : GrayCategory) {a b c : Γ.Obj}
    {g₁ g₂ : Γ.Hom₁ b c} {β₁ β₂ : Γ.Hom₂ g₁ g₂} (h : β₁ = β₂) (f : Γ.Hom₁ a b) :
    Γ.whiskerR₃ ((Γ.hom b c).eqToHom₂ h) f =
    (Γ.hom a c).eqToHom₂ (congrArg (fun β => Γ.whiskerR₂ β f) h) := by
  cases h; exact Γ.whiskerR₃_id β₁ f

private theorem gray_inter_eqToHom₂_right (Γ : GrayCategory) {a b c : Γ.Obj}
    {g₁ g₂ : Γ.Hom₁ b c} (β : Γ.Hom₂ g₁ g₂) {f₁ f₂ : Γ.Hom₁ a b} (h : f₁ = f₂) :
    ∃ heq, Γ.inter β (Γ.eqToHom₂ h) = (Γ.hom a c).eqToHom₂ heq := by
  cases h
  exact ⟨_, s2c_vcomp_eqToHom₂_cancel_left (Γ.hom a c) _ _ (Γ.inter_id_right β f₁)⟩

private theorem s2c_eqToHom₂_of_conj (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {hq : x₂ = y₂} {hp : x₁ = y₁}
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {hB : B₁ = B₂}
    {h1 : K.comp₁ (K.eqToHom₁ hq) A₁ = K.comp₁ B₁ (K.eqToHom₁ hp)}
    {h2 : K.comp₁ (K.eqToHom₁ hq) A₂ = K.comp₁ B₂ (K.eqToHom₁ hp)}
    (h : K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.eqToHom₁ hq) Φ) =
         K.vcomp (K.whiskerR (K.eqToHom₂ hB) (K.eqToHom₁ hp)) (K.eqToHom₂ h1)) :
    ∃ hA : A₁ = A₂, Φ = K.eqToHom₂ hA := by
  cases hq; cases hp; cases hB
  change K.comp₁ (K.id₁ x₂) A₁ = K.comp₁ B₁ (K.id₁ x₁) at h1
  change K.comp₁ (K.id₁ x₂) A₂ = K.comp₁ B₁ (K.id₁ x₁) at h2
  have h1' : A₁ = B₁ := (K.id_comp₁ A₁).symm.trans (h1.trans (K.comp₁_id B₁))
  have h2' : A₂ = B₁ := (K.id_comp₁ A₂).symm.trans (h2.trans (K.comp₁_id B₁))
  cases h1'; cases h2'
  refine ⟨rfl, ?_⟩
  have hL : K.vcomp (K.eqToHom₂ (K.comp₁_id A₁))
      (K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.id₁ x₂) Φ)) =
      K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ A₁)) := by
    rw [← K.vcomp_assoc, s2c_eqToHom₂_vcomp]
    exact K.id_hcomp Φ
  have hR : K.vcomp (K.eqToHom₂ (K.comp₁_id A₁))
      (K.vcomp (K.whiskerR (K.id₂ A₁) (K.id₁ x₁)) (K.eqToHom₂ h1)) =
      K.eqToHom₂ (K.id_comp₁ A₁) := by
    change K.vcomp (K.eqToHom₂ (K.comp₁_id A₁))
      (K.vcomp (K.hcomp (K.id₂ A₁) (K.id₂ (K.id₁ x₁))) (K.eqToHom₂ h1)) = _
    rw [K.hcomp_id, K.id_vcomp]
    exact s2c_eqToHom₂_vcomp K h1 (K.comp₁_id A₁)
  have hEq : K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ A₁)) = K.eqToHom₂ (K.id_comp₁ A₁) :=
    hL.symm.trans ((congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id A₁))) h).trans hR)
  have hCancel := congrArg (fun Z => K.vcomp Z (K.eqToHom₂ (K.id_comp₁ A₁).symm)) hEq
  rw [K.vcomp_assoc, s2c_eqToHom₂_vcomp] at hCancel
  change K.vcomp Φ (K.id₂ A₁) = K.id₂ A₁ at hCancel
  rw [K.vcomp_id] at hCancel
  exact hCancel

/-- Hom strict 2-category of the genuine strict coslice Gray-category `a / Γ`:
- 1-cells `(b, p) → (c, q)` are pairs `⟨f : b → c, f ∘ p = q⟩`.
- 2-cells `f ⇒ g` are pairs `⟨α : f.1 ⇒ g.1, α ▷₂ p = eqToHom₂ (f.2 · g.2⁻¹)⟩`.
- 3-cells `α ⇛ β` are pairs `⟨Φ : α.1 ⇛ β.1, Φ ▷₃ p = eqToHom₂ (α.2 · β.2⁻¹)⟩`. -/
abbrev cosliceHomCore (Γ : GrayCategory) (a : Γ.Obj)
    (x y : Σ b : Γ.Obj, Γ.Hom₁ a b) : Strict2CatCore where
  Obj := { f : Γ.Hom₁ x.1 y.1 // Γ.comp₁ f x.2 = y.2 }
  Hom f g := { α : Γ.Hom₂ f.1 g.1 // Γ.whiskerR₂ α x.2 = Γ.eqToHom₂ (f.2.trans g.2.symm) }
  Hom2 α β := { Φ : Γ.Hom₃ α.1 β.1 //
    Γ.whiskerR₃ Φ x.2 = (Γ.hom a y.1).eqToHom₂ (α.2.trans β.2.symm) }
  id₁ f := ⟨(Γ.hom x.1 y.1).id₁ f.1, by
    rw [Γ.whiskerR₂_id]; rfl⟩
  comp₁ β α := ⟨(Γ.hom x.1 y.1).comp₁ β.1 α.1, by
    rw [Γ.whiskerR₂_comp, β.2, α.2, gray_eqToHom₂_comp]⟩
  id_comp₁ α := Subtype.ext ((Γ.hom x.1 y.1).id_comp₁ α.1)
  comp₁_id α := Subtype.ext ((Γ.hom x.1 y.1).comp₁_id α.1)
  assoc₁ γ β α := Subtype.ext ((Γ.hom x.1 y.1).assoc₁ γ.1 β.1 α.1)
  id₂ α := ⟨(Γ.hom x.1 y.1).id₂ α.1, by
    rw [Γ.whiskerR₃_id]; rfl⟩
  vcomp Ψ Φ := ⟨(Γ.hom x.1 y.1).vcomp Ψ.1 Φ.1, by
    rw [Γ.whiskerR₃_vcomp, Ψ.2, Φ.2, s2c_eqToHom₂_vcomp]⟩
  id_vcomp Φ := Subtype.ext ((Γ.hom x.1 y.1).id_vcomp Φ.1)
  vcomp_id Φ := Subtype.ext ((Γ.hom x.1 y.1).vcomp_id Φ.1)
  vcomp_assoc Θ Ψ Φ := Subtype.ext ((Γ.hom x.1 y.1).vcomp_assoc Θ.1 Ψ.1 Φ.1)
  hcomp Ψ Φ := ⟨(Γ.hom x.1 y.1).hcomp Ψ.1 Φ.1, by
    have hh := Γ.whiskerR₃_hcomp Ψ.1 Φ.1 x.2
    rw [Ψ.2, Φ.2, s2c_eqToHom₂_hcomp, s2c_eqToHom₂_vcomp] at hh
    exact s2c_vcomp_eqToHom₂_cancel_left (Γ.hom a y.1) _ _ hh⟩
  hcomp_id β α := Subtype.ext ((Γ.hom x.1 y.1).hcomp_id β.1 α.1)
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := Subtype.ext ((Γ.hom x.1 y.1).interchange Ψ₂.1 Ψ₁.1 Φ₂.1 Φ₁.1)

private theorem cosliceHomCore_eqToHom₂_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g : (cosliceHomCore Γ a x y).Obj}
    {α β : (cosliceHomCore Γ a x y).Hom f g} (h : α = β) :
    ((cosliceHomCore Γ a x y).eqToHom₂ h).1 = (Γ.hom x.1 y.1).eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

abbrev cosliceHom (Γ : GrayCategory) (a : Γ.Obj)
    (x y : Σ b : Γ.Obj, Γ.Hom₁ a b) : Strict2Cat where
  toStrict2CatCore := cosliceHomCore Γ a x y
  id_hcomp Φ := Subtype.ext (by
    change (Γ.hom x.1 y.1).vcomp _ _ = (Γ.hom x.1 y.1).vcomp _ _
    simp only [cosliceHomCore_eqToHom₂_val]; exact (Γ.hom x.1 y.1).id_hcomp Φ.1)
  hcomp_id_right Φ := Subtype.ext (by
    change (Γ.hom x.1 y.1).vcomp _ _ = (Γ.hom x.1 y.1).vcomp _ _
    simp only [cosliceHomCore_eqToHom₂_val]; exact (Γ.hom x.1 y.1).hcomp_id_right Φ.1)
  hcomp_assoc Θ Ψ Φ := Subtype.ext (by
    change (Γ.hom x.1 y.1).vcomp _ _ = (Γ.hom x.1 y.1).vcomp _ _
    simp only [cosliceHomCore_eqToHom₂_val]; exact (Γ.hom x.1 y.1).hcomp_assoc Θ.1 Ψ.1 Φ.1)

private theorem cosliceHom_comp₁_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g h : (cosliceHom Γ a x y).Obj}
    (β : (cosliceHom Γ a x y).Hom g h) (α : (cosliceHom Γ a x y).Hom f g) :
    ((cosliceHom Γ a x y).comp₁ β α).1 = (Γ.hom x.1 y.1).comp₁ β.1 α.1 := rfl

private theorem cosliceHom_vcomp_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g : (cosliceHom Γ a x y).Obj}
    {α β γ : (cosliceHom Γ a x y).Hom f g}
    (Ψ : (cosliceHom Γ a x y).Hom2 β γ) (Φ : (cosliceHom Γ a x y).Hom2 α β) :
    ((cosliceHom Γ a x y).vcomp Ψ Φ).1 = (Γ.hom x.1 y.1).vcomp Ψ.1 Φ.1 := rfl

private theorem cosliceHom_eqToHom₁_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g : (cosliceHom Γ a x y).Obj} (h : f = g) :
    ((cosliceHom Γ a x y).eqToHom₁ h).1 = Γ.eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

private theorem cosliceHom_eqToHom₂_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g : (cosliceHom Γ a x y).Obj}
    {α β : (cosliceHom Γ a x y).Hom f g} (h : α = β) :
    ((cosliceHom Γ a x y).eqToHom₂ h).1 = (Γ.hom x.1 y.1).eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

private theorem cosliceHom_whiskerL_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g h : (cosliceHom Γ a x y).Obj}
    (β : (cosliceHom Γ a x y).Hom g h) {α₁ α₂ : (cosliceHom Γ a x y).Hom f g}
    (Φ : (cosliceHom Γ a x y).Hom2 α₁ α₂) :
    ((cosliceHom Γ a x y).whiskerL β Φ).1 = (Γ.hom x.1 y.1).whiskerL β.1 Φ.1 := rfl

private theorem cosliceHom_whiskerR_val (Γ : GrayCategory) (a : Γ.Obj)
    {x y : Σ b : Γ.Obj, Γ.Hom₁ a b} {f g h : (cosliceHom Γ a x y).Obj}
    {β₁ β₂ : (cosliceHom Γ a x y).Hom g h} (Ψ : (cosliceHom Γ a x y).Hom2 β₁ β₂)
    (α : (cosliceHom Γ a x y).Hom f g) :
    ((cosliceHom Γ a x y).whiskerR Ψ α).1 = (Γ.hom x.1 y.1).whiskerR Ψ.1 α.1 := rfl

private theorem coslice_nat_square_congr (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {q₁ q₂ : K.Hom x₂ y₂} {p₁ p₂ : K.Hom x₁ y₁}
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {Ψ : K.Hom2 B₁ B₂}
    {h1 : K.comp₁ q₁ A₁ = K.comp₁ B₁ p₁} {h2 : K.comp₁ q₁ A₂ = K.comp₁ B₂ p₁}
    {h1' : K.comp₁ q₂ A₁ = K.comp₁ B₁ p₂} {h2' : K.comp₁ q₂ A₂ = K.comp₁ B₂ p₂}
    (h : K.vcomp (K.eqToHom₂ h2') (K.whiskerL q₂ Φ) = K.vcomp (K.whiskerR Ψ p₂) (K.eqToHom₂ h1')) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL q₁ Φ) = K.vcomp (K.whiskerR Ψ p₁) (K.eqToHom₂ h1) := by
  cases hq; cases hp; exact h

/-- Underlying `GrayCore` of the strict coslice Gray-category `a / Γ`. -/
abbrev CosliceGrayCore (Γ : GrayCategory) (a : Γ.Obj) : GrayCore where
  Obj := Σ b : Γ.Obj, Γ.Hom₁ a b
  hom x y := cosliceHom Γ a x y
  id₁ x := ⟨Γ.id₁ x.1, Γ.id_comp₁ x.2⟩
  comp₁ g f := ⟨Γ.comp₁ g.1 f.1, by rw [Γ.assoc₁, f.2, g.2]⟩
  id_comp₁ f := Subtype.ext (Γ.id_comp₁ f.1)
  comp₁_id f := Subtype.ext (Γ.comp₁_id f.1)
  assoc₁ h g f := Subtype.ext (Γ.assoc₁ h.1 g.1 f.1)
  whiskerL₂ {x _ _} g {_ _} α := ⟨Γ.whiskerL₂ g.1 α.1, by
    have hm := Γ.whisker_mid₂ g.1 α.1 x.2
    rw [α.2, gray_whiskerL₂_eqToHom₂] at hm
    have hstep := congrArg (fun k => (Γ.hom a _).comp₁ (Γ.eqToHom₂ (Γ.assoc₁ g.1 _ x.2).symm) k) hm
    rw [← (Γ.hom a _).assoc₁, gray_eqToHom₂_comp, GrayCore.eqToHom₂_refl,
        (Γ.hom a _).id_comp₁, gray_eqToHom₂_comp, gray_eqToHom₂_comp] at hstep
    exact hstep⟩
  whiskerR₂ {x _ _ _ _} β f := ⟨Γ.whiskerR₂ β.1 f.1, by
    have hm := Γ.whiskerR_comp₂ β.1 f.1 x.2
    have hβ : Γ.whiskerR₂ β.1 (Γ.comp₁ f.1 x.2) = Γ.eqToHom₂ _ :=
      gray_whiskerR₂_congr Γ β.1 f.2 β.2
    rw [hβ] at hm
    have hstep := congrArg (fun k => (Γ.hom a _).comp₁ (Γ.eqToHom₂ (Γ.assoc₁ _ f.1 x.2).symm) k) hm
    rw [← (Γ.hom a _).assoc₁, gray_eqToHom₂_comp, GrayCore.eqToHom₂_refl,
        (Γ.hom a _).id_comp₁, gray_eqToHom₂_comp, gray_eqToHom₂_comp] at hstep
    exact hstep⟩
  whiskerL₃ {x _ _} g {_ _ _ _} Φ := ⟨Γ.whiskerL₃ g.1 Φ.1, by
    have hm := Γ.whisker_mid₃ g.1 Φ.1 x.2
    rw [Φ.2, gray_whiskerL₃_eqToHom₂] at hm
    obtain ⟨_, hEq⟩ := s2c_eqToHom₂_of_conj (Γ.hom a _) hm
    exact hEq⟩
  whiskerR₃ {x _ _ _ _ _ _} Ψ f := ⟨Γ.whiskerR₃ Ψ.1 f.1, by
    have hm := Γ.whiskerR_comp₃ Ψ.1 f.1 x.2
    obtain ⟨_, hΨeq⟩ := gray_whiskerR₃_congr Γ Ψ.1 f.2 Ψ.2
    rw [hΨeq] at hm
    obtain ⟨_, hEq⟩ := s2c_eqToHom₂_of_conj (Γ.hom a _) hm
    exact hEq⟩
  whiskerL₂_id {_ _ _} g f := Subtype.ext (Γ.whiskerL₂_id g.1 f.1)
  whiskerL₂_comp {_ _ _} g {_ _ _} α₂ α₁ := Subtype.ext (Γ.whiskerL₂_comp g.1 α₂.1 α₁.1)
  whiskerL₃_id {_ _ _} g {_ _} α := Subtype.ext (Γ.whiskerL₃_id g.1 α.1)
  whiskerL₃_vcomp {_ _ _} g {_ _ _ _ _} Φ₂ Φ₁ := Subtype.ext (Γ.whiskerL₃_vcomp g.1 Φ₂.1 Φ₁.1)
  whiskerL₃_hcomp {_ _ _} g {_ _ _ _ _ _ _} Ψ Φ := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val]
    exact Γ.whiskerL₃_hcomp g.1 Ψ.1 Φ.1)
  whiskerR₂_id {_ _ _} g f := Subtype.ext (Γ.whiskerR₂_id g.1 f.1)
  whiskerR₂_comp {_ _ _ _ _ _} β₂ β₁ f := Subtype.ext (Γ.whiskerR₂_comp β₂.1 β₁.1 f.1)
  whiskerR₃_id {_ _ _ _ _} β f := Subtype.ext (Γ.whiskerR₃_id β.1 f.1)
  whiskerR₃_vcomp {_ _ _ _ _ _ _ _} Ψ₂ Ψ₁ f := Subtype.ext (Γ.whiskerR₃_vcomp Ψ₂.1 Ψ₁.1 f.1)
  whiskerR₃_hcomp {_ _ _ _ _ _ _ _ _ _} Ψ Φ f := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val]
    exact Γ.whiskerR₃_hcomp Ψ.1 Φ.1 f.1)
  id_whiskerL₂ {_ _ _ _} α := Subtype.ext (by
    change (Γ.hom _ _).comp₁ _ _ = (Γ.hom _ _).comp₁ _ _
    simp only [cosliceHom_eqToHom₁_val]
    exact Γ.id_whiskerL₂ α.1)
  whiskerR_id₂ {_ _ _ _} β := Subtype.ext (by
    change (Γ.hom _ _).comp₁ _ _ = (Γ.hom _ _).comp₁ _ _
    simp only [cosliceHom_eqToHom₁_val]
    exact Γ.whiskerR_id₂ β.1)
  comp_whiskerL₂ {_ _ _ _} h g {_ _} α := Subtype.ext (by
    change (Γ.hom _ _).comp₁ _ _ = (Γ.hom _ _).comp₁ _ _
    simp only [cosliceHom_eqToHom₁_val]
    exact Γ.comp_whiskerL₂ h.1 g.1 α.1)
  whiskerR_comp₂ {_ _ _ _ _ _} γ g f := Subtype.ext (by
    change (Γ.hom _ _).comp₁ _ _ = (Γ.hom _ _).comp₁ _ _
    simp only [cosliceHom_eqToHom₁_val]
    exact Γ.whiskerR_comp₂ γ.1 g.1 f.1)
  whisker_mid₂ {_ _ _ _} h {_ _} β f := Subtype.ext (by
    change (Γ.hom _ _).comp₁ _ _ = (Γ.hom _ _).comp₁ _ _
    simp only [cosliceHom_eqToHom₁_val]
    exact Γ.whisker_mid₂ h.1 β.1 f.1)
  id_whiskerL₃ {_ _ _ _ _ _} Φ := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.id_whiskerL₃ Φ.1)
  whiskerR_id₃ {_ _ _ _ _ _} Ψ := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.whiskerR_id₃ Ψ.1)
  comp_whiskerL₃ {_ _ _ _} h g {_ _ _ _} Φ := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.comp_whiskerL₃ h.1 g.1 Φ.1)
  whiskerR_comp₃ {_ _ _ _ _ _ _ _} Θ g f := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.whiskerR_comp₃ Θ.1 g.1 f.1)
  whisker_mid₃ {_ _ _ _} h {_ _ _ _} Ψ f := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.whisker_mid₃ h.1 Ψ.1 f.1)

/-- **Strict Coslice Gray-Category `a / Γ`:**
The total space of the genuinely context-dependent representable type family
`x : Γ ⊢ Hom₁_Γ(a, x)`, enforcing exact 1-cell, 2-cell (`α ▷₂ p = eqToHom₂`),
and 3-cell (`Φ ▷₃ p = eqToHom₂`) triangle compatibility and satisfying all nine
Gray-category axioms (G1)–(G9). -/
abbrev CosliceGray (Γ : GrayCategory) (a : Γ.Obj) : GrayCategory where
  toGrayCore := CosliceGrayCore Γ a
  inter {x _ _ _ _ _ _} β α := ⟨Γ.inter β.1 α.1, by
    have hm := Γ.inter_whiskerR β.1 α.1 x.2
    have hIr : ∃ h, Γ.inter β.1 (Γ.whiskerR₂ α.1 x.2) = (Γ.hom a _).eqToHom₂ h := by
      rw [α.2]; exact gray_inter_eqToHom₂_right Γ β.1 _
    obtain ⟨_, hIreq⟩ := hIr
    rw [hIreq] at hm
    obtain ⟨_, hEq⟩ := s2c_eqToHom₂_of_conj (Γ.hom a _) hm
    exact hEq⟩
  interInv {x _ _ _ _ _ _} β α := ⟨Γ.interInv β.1 α.1, by
    have hI : ∃ h, Γ.whiskerR₃ (Γ.inter β.1 α.1) x.2 = (Γ.hom a _).eqToHom₂ h := by
      have hm := Γ.inter_whiskerR β.1 α.1 x.2
      have hIr : ∃ h, Γ.inter β.1 (Γ.whiskerR₂ α.1 x.2) = (Γ.hom a _).eqToHom₂ h := by
        rw [α.2]; exact gray_inter_eqToHom₂_right Γ β.1 _
      obtain ⟨_, hIreq⟩ := hIr
      rw [hIreq] at hm
      exact s2c_eqToHom₂_of_conj (Γ.hom a _) hm
    obtain ⟨h1, hIeq⟩ := hI
    have hcomp := congrArg (fun Z => Γ.whiskerR₃ Z x.2) (Γ.inter_inv_comp β.1 α.1)
    rw [Γ.whiskerR₃_vcomp, Γ.whiskerR₃_id, hIeq] at hcomp
    have hcancel := congrArg (fun Z => (Γ.hom a _).vcomp Z ((Γ.hom a _).eqToHom₂ h1.symm)) hcomp
    rw [(Γ.hom a _).vcomp_assoc, s2c_eqToHom₂_vcomp] at hcancel
    change (Γ.hom a _).vcomp (Γ.whiskerR₃ (Γ.interInv β.1 α.1) x.2) ((Γ.hom a _).id₂ _) =
           (Γ.hom a _).vcomp ((Γ.hom a _).id₂ _) ((Γ.hom a _).eqToHom₂ h1.symm) at hcancel
    rw [(Γ.hom a _).vcomp_id, (Γ.hom a _).id_vcomp] at hcancel
    exact hcancel⟩
  inter_inv_comp {_ _ _ _ _ _ _} β α := Subtype.ext (Γ.inter_inv_comp β.1 α.1)
  inter_comp_inv {_ _ _ _ _ _ _} β α := Subtype.ext (Γ.inter_comp_inv β.1 α.1)
  inter_natural {_ _ _ _ _ _ _ _ _ _ _} Ψ Φ := Subtype.ext (Γ.inter_natural Ψ.1 Φ.1)
  inter_id_left {_ _ _} g {_ _} α := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = _
    simp only [cosliceHom_eqToHom₂_val]; exact Γ.inter_id_left g.1 α.1)
  inter_id_right {_ _ _ _ _} β f := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = _
    simp only [cosliceHom_eqToHom₂_val]; exact Γ.inter_id_right β.1 f.1)
  inter_comp_left {_ _ _ _ _ _ _ _} β₂ β₁ α := Subtype.ext (by
    change Γ.inter _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    exact Γ.inter_comp_left β₂.1 β₁.1 α.1)
  inter_comp_right {_ _ _ _ _ _ _ _} β α₂ α₁ := Subtype.ext (by
    change Γ.inter _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    exact Γ.inter_comp_right β.1 α₂.1 α₁.1)
  inter_whiskerL {_ _ _ _} h {_ _ _ _} β α := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.inter_whiskerL h.1 β.1 α.1)
  inter_whiskerR {_ _ _ _ _ _ _ _} β α e := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.inter_whiskerR β.1 α.1 e.1)
  inter_whiskerMid {_ _ _ _ _ _} γ g {_ _} α := Subtype.ext (by
    change (Γ.hom _ _).vcomp _ _ = (Γ.hom _ _).vcomp _ _
    simp only [cosliceHom_eqToHom₂_val, cosliceHom_whiskerL_val, cosliceHom_whiskerR_val]
    apply coslice_nat_square_congr (Γ.hom _ _)
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact cosliceHom_eqToHom₁_val Γ a _
    · exact Γ.inter_whiskerMid γ.1 g.1 α.1)

/-- Canonical strict Gray-functor projection `a / Γ → Γ` (`⟨b, p⟩ ↦ b`). -/
abbrev cosliceProj (Γ : GrayCategory) (a : Γ.Obj) :
    StrictGrayFunctor (CosliceGray Γ a) Γ where
  map₀ x := x.1
  map₁ f := f.1
  map₂ α := α.1
  map₃ Φ := Φ.1
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ {_ _ _ _ _ _ _} _ _ := rfl
  map_whiskerL₂ {_ _ _} _ {_ _} α := by
    simp only [GrayCore.eqToHom₂_refl, (Γ.hom _ _).id_comp₁, (Γ.hom _ _).comp₁_id]
  map_whiskerR₂ {_ _ _ _ _} β _ := by
    simp only [GrayCore.eqToHom₂_refl, (Γ.hom _ _).id_comp₁, (Γ.hom _ _).comp₁_id]
  map_inter {_ _ _ _ _ _ _} β α hsrc htgt :=
    (StrictGrayFunctor.id Γ).map_inter β.1 α.1 hsrc htgt
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} _ _ := by
    simp only [Strict2CatCore.eqToHom₂_refl, (Γ.hom _ _).id_vcomp, (Γ.hom _ _).vcomp_id]
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ :=
    (StrictGrayFunctor.id Γ).map_whiskerL₃ g.1 Φ.1
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f :=
    (StrictGrayFunctor.id Γ).map_whiskerR₃ Ψ.1 f.1

/-- **Genuine Context-Dependent Type `x : Γ ⊢ Hom₁_Γ(a, x)`:**
Unlike `GrayDisplay.weaken`, the fiber of `cosliceDisplay Γ a` over `b : Γ.Obj`
is canonically equivalent to `Γ.Hom₁ a b` — genuinely varying with `b`! -/
abbrev cosliceDisplay (Γ : GrayCategory) (a : Γ.Obj) : GrayDisplay Γ where
  total := CosliceGray Γ a
  proj := cosliceProj Γ a

/-- **Genuine Covariant Directed Fibration on `x : Γ ⊢ Hom₁_Γ(a, x)`:**
Transport `tr₀ f ⟨b, p⟩` is genuine directed postcomposition `⟨c, Γ.comp₁ f p⟩`! -/
def cosliceFibration (Γ : GrayCategory) (a : Γ.Obj) :
    CovariantGrayFibration Γ (cosliceDisplay Γ a) where
  tr₀ {_ c} f x :=
    match x with
    | ⟨⟨_, p⟩, rfl⟩ => ⟨⟨c, Γ.comp₁ f p⟩, rfl⟩
  lift₁ {_ _} f x :=
    match x with
    | ⟨⟨_, _⟩, rfl⟩ => ⟨f, rfl⟩
  lift₁_over {_ _} f x :=
    match x with
    | ⟨⟨_, _⟩, rfl⟩ => HEq.rfl
  factor₁ {_ _ _} g f x z h hh :=
    match x, z, h, hh with
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, ⟨h1, h2⟩, hh =>
      ⟨g, by
        have h1eq : h1 = Γ.comp₁ g f := eq_of_heq hh
        rw [h1eq, Γ.assoc₁] at h2
        exact h2⟩
  factor₁_over {_ _ _} g f x z h hh :=
    match x, z, h, hh with
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, ⟨_, _⟩, _ => HEq.rfl
  factor₁_comp {_ _ _} g f x z h hh :=
    match x, z, h, hh with
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, ⟨_, _⟩, hh => Subtype.ext (eq_of_heq hh).symm
  factor₁_uniq {_ _ _} g f x z h hh k hk _ :=
    match x, z, h, hh, k, hk with
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, ⟨_, _⟩, _, ⟨_, _⟩, hk => Subtype.ext (eq_of_heq hk)

/-! ## 6. Representable 2-Cell & 3-Cell Transport on `CosliceGray` (`tr₂`/`tr₃` in `Γ.hom a c`) -/

/-- Extract the underlying 1-cell `p : Γ.Hom₁ a b` from `x : (cosliceDisplay Γ a).Fiber₀ b`. -/
def coslicePath {Γ : GrayCategory} {a b : Γ.Obj}
    (x : (cosliceDisplay Γ a).Fiber₀ b) : Γ.Hom₁ a b :=
  match x with
  | ⟨⟨_, p⟩, rfl⟩ => p

/-- 0-cell transport on `cosliceDisplay Γ a` acts on paths by directed postcomposition. -/
theorem cosliceTr₀_path (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    (f : Γ.Hom₁ b c) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    coslicePath ((cosliceFibration Γ a).tr₀ f x) = Γ.comp₁ f (coslicePath x) := by
  rcases x with ⟨⟨_, p⟩, rfl⟩; rfl

/-- **Covariant 2-Cell Transport on the Strict Coslice `a / Γ` (`cosliceTr₂`):**
Because `CosliceGray Γ a` is the strict coslice (vertical 1-cells over `id₁ c` force
strict equality `f ∘ p = g ∘ p`), covariant 2-cell transport along `α : f ⇒ g` lands
in the fiber hom-2-category `Γ.hom a c` as right whiskering `α ▷₂ p : f ∘ p ⇒ g ∘ p`. -/
def cosliceTr₂ (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f g : Γ.Hom₁ b c} (α : Γ.Hom₂ f g) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    Γ.Hom₂ (Γ.comp₁ f (coslicePath x)) (Γ.comp₁ g (coslicePath x)) :=
  Γ.whiskerR₂ α (coslicePath x)

/-- **Covariant 3-Cell Transport on the Strict Coslice `a / Γ` (`cosliceTr₃`):**
Transports a 3-cell `Φ : α ⇛ β` to `Φ ▷₃ p : cosliceTr₂ α x ⇛ cosliceTr₂ β x` in `Γ.hom a c`. -/
def cosliceTr₃ (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f g : Γ.Hom₁ b c} {α β : Γ.Hom₂ f g}
    (Φ : Γ.Hom₃ α β) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    Γ.Hom₃ (cosliceTr₂ Γ a α x) (cosliceTr₂ Γ a β x) :=
  Γ.whiskerR₃ Φ (coslicePath x)

/-- `cosliceTr₂` preserves identity 2-cells. -/
theorem cosliceTr₂_id (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    (f : Γ.Hom₁ b c) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    cosliceTr₂ Γ a ((Γ.hom b c).id₁ f) x =
      (Γ.hom a c).id₁ (Γ.comp₁ f (coslicePath x)) :=
  Γ.whiskerR₂_id f (coslicePath x)

/-- `cosliceTr₂` preserves vertical 2-cell composition. -/
theorem cosliceTr₂_vcomp (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f g h : Γ.Hom₁ b c} (β : Γ.Hom₂ g h) (α : Γ.Hom₂ f g)
    (x : (cosliceDisplay Γ a).Fiber₀ b) :
    cosliceTr₂ Γ a ((Γ.hom b c).comp₁ β α) x =
      (Γ.hom a c).comp₁ (cosliceTr₂ Γ a β x) (cosliceTr₂ Γ a α x) :=
  Γ.whiskerR₂_comp β α (coslicePath x)

/-- `cosliceTr₃` preserves identity 3-cells. -/
theorem cosliceTr₃_id (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f g : Γ.Hom₁ b c} (α : Γ.Hom₂ f g) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    cosliceTr₃ Γ a ((Γ.hom b c).id₂ α) x =
      (Γ.hom a c).id₂ (cosliceTr₂ Γ a α x) :=
  Γ.whiskerR₃_id α (coslicePath x)

/-- `cosliceTr₃` preserves vertical 3-cell composition. -/
theorem cosliceTr₃_vcomp (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f g : Γ.Hom₁ b c} {α β γ : Γ.Hom₂ f g}
    (Ψ : Γ.Hom₃ β γ) (Φ : Γ.Hom₃ α β) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    cosliceTr₃ Γ a ((Γ.hom b c).vcomp Ψ Φ) x =
      (Γ.hom a c).vcomp (cosliceTr₃ Γ a Ψ x) (cosliceTr₃ Γ a Φ x) :=
  Γ.whiskerR₃_vcomp Ψ Φ (coslicePath x)

/-- `cosliceTr₃` preserves horizontal 3-cell composition (up to `cosliceTr₂_vcomp`). -/
theorem cosliceTr₃_hcomp (Γ : GrayCategory) (a : Γ.Obj) {b c : Γ.Obj}
    {f₁ f₂ f₃ : Γ.Hom₁ b c} {β₁ β₂ : Γ.Hom₂ f₂ f₃} {α₁ α₂ : Γ.Hom₂ f₁ f₂}
    (Ψ : Γ.Hom₃ β₁ β₂) (Φ : Γ.Hom₃ α₁ α₂) (x : (cosliceDisplay Γ a).Fiber₀ b) :
    (Γ.hom a c).vcomp ((Γ.hom a c).eqToHom₂ (cosliceTr₂_vcomp Γ a β₂ α₂ x))
      (cosliceTr₃ Γ a ((Γ.hom b c).hcomp Ψ Φ) x) =
    (Γ.hom a c).vcomp ((Γ.hom a c).hcomp (cosliceTr₃ Γ a Ψ x) (cosliceTr₃ Γ a Φ x))
      ((Γ.hom a c).eqToHom₂ (cosliceTr₂_vcomp Γ a β₁ α₁ x)) :=
  Γ.whiskerR₃_hcomp Ψ Φ (coslicePath x)

end TriDHTT
