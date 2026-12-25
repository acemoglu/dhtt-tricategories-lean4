/-
  TriDHTT — Graded Directed 3-Computads, Globular DHTT Syntax & Strictification
  Implements:
  1. Canonical 1-cell paths `Path1` with strict composition and hetero-mass grading;
  2. Raw globular DHTT 1-cell syntax `RawTm1`, typing, conversion `Conv1`, and
     constructive strictification `norm₁` (sound & complete);
  3. Canonical 2-cell sesquicategory paths `Path2` (over `AtomCore`), satisfying all
     strict 2-category and sesquicategory whiskering laws without any `Quot`;
  4. Raw globular DHTT 2-cell syntax `RawTm2` and constructive strictification `norm₂`;
  5. Full Graded Directed 3-Computad `Computad3` with multi-strata polarity floors
     `Δ_min(1) = Δ_min(2) = Δ_min(3) = 1`.
-/
import TriDHTT.Bidegree
import TriDHTT.GrayCategory

set_option autoImplicit false

namespace TriDHTT


/-! ## 1. Dimension 1: Free Directed 1-Cell Paths & Raw DHTT 1-Cells -/

/-- Free 1-cell paths over 1-generators `Gen1 : Obj0 → Obj0 → Type`.
`cons step rest` runs `step : a → b` followed by `rest : b → c`. -/
inductive Path1 {Obj0 : Type} (Gen1 : Obj0 → Obj0 → Type) : Obj0 → Obj0 → Type where
  | id (a : Obj0) : Path1 Gen1 a a
  | cons {a b c : Obj0} (step : Gen1 a b) (rest : Path1 Gen1 b c) : Path1 Gen1 a c

namespace Path1

/-- Categorical 1-cell composition `g ∘₁ f`: execute `f : a → b`, then `g : b → c`. -/
def comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b c : Obj0}
    (g : Path1 Gen1 b c) : Path1 Gen1 a b → Path1 Gen1 a c
  | .id _ => g
  | .cons step rest => .cons step (comp g rest)

/-- Embed a single 1-generator as a length-1 path. -/
def single {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    (c₁ : Gen1 a b) : Path1 Gen1 a b :=
  .cons c₁ (.id b)

@[simp] theorem comp_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    (f : Path1 Gen1 a b) : comp f (.id a) = f := rfl

@[simp] theorem id_comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    (f : Path1 Gen1 a b) : comp (.id b) f = f := by
  induction f with
  | id _ => rfl
  | cons s rest ih => simp only [comp, ih]

theorem assoc {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b c d : Obj0}
    (h : Path1 Gen1 c d) (g : Path1 Gen1 b c) (f : Path1 Gen1 a b) :
    comp (comp h g) f = comp h (comp g f) := by
  induction f with
  | id _ => rfl
  | cons s rest ih => simp only [comp, ih]

/-- 1-cell bidegree evaluated along a path. -/
def deg {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (degGen : ∀ ⦃a b : Obj0⦄, Gen1 a b → Bidegree) {a b : Obj0} :
    Path1 Gen1 a b → Bidegree
  | .id _ => 0
  | .cons s rest => deg degGen rest + degGen s

@[simp] theorem deg_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (degGen : ∀ ⦃a b : Obj0⦄, Gen1 a b → Bidegree) (a : Obj0) :
    deg (Gen1 := Gen1) degGen (.id a) = 0 := rfl

theorem deg_comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (degGen : ∀ ⦃a b : Obj0⦄, Gen1 a b → Bidegree) {a b c : Obj0}
    (g : Path1 Gen1 b c) (f : Path1 Gen1 a b) :
    deg degGen (comp g f) = deg degGen g + deg degGen f := by
  induction f with
  | id _ =>
    simp only [comp_id, deg_id, Bidegree.add_zero]
  | cons s rest ih =>
    simp only [comp, deg, ih, Bidegree.add_assoc]

theorem deg_single {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (degGen : ∀ ⦃a b : Obj0⦄, Gen1 a b → Bidegree) {a b : Obj0} (c₁ : Gen1 a b) :
    deg degGen (single c₁) = degGen c₁ := by
  simp only [single, deg, Bidegree.zero_add]

/-- Number of directed 1-generators in a 1-cell path. -/
def length {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0} :
    Path1 Gen1 a b → Nat
  | .id _ => 0
  | .cons _ rest => 1 + length rest

theorem length_comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b c : Obj0}
    (g : Path1 Gen1 b c) (f : Path1 Gen1 a b) :
    length (comp g f) = length g + length f := by
  induction f with
  | id _ => simp only [comp_id, length, Nat.add_zero]
  | cons _ rest ih =>
    simp only [comp, length, ih]
    omega

end Path1

/-- Raw globular DHTT 1-cell terms `Hom¹_A(a, b)`. -/
inductive RawTm1 {Obj0 : Type} (Gen1 : Obj0 → Obj0 → Type) : Obj0 → Obj0 → Type where
  | gen {a b : Obj0} (c₁ : Gen1 a b) : RawTm1 Gen1 a b
  | id (a : Obj0) : RawTm1 Gen1 a a
  | comp {a b c : Obj0} (g : RawTm1 Gen1 b c) (f : RawTm1 Gen1 a b) : RawTm1 Gen1 a c

/-- 1-cell equational conversion `f ≡₁ g` in globular DHTT. -/
inductive Conv1 {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} :
    ∀ {a b : Obj0}, RawTm1 Gen1 a b → RawTm1 Gen1 a b → Prop where
  | refl {a b : Obj0} (f : RawTm1 Gen1 a b) : Conv1 f f
  | symm {a b : Obj0} {f g : RawTm1 Gen1 a b} : Conv1 f g → Conv1 g f
  | trans {a b : Obj0} {f g h : RawTm1 Gen1 a b} : Conv1 f g → Conv1 g h → Conv1 f h
  | congComp {a b c : Obj0} {g₁ g₂ : RawTm1 Gen1 b c} {f₁ f₂ : RawTm1 Gen1 a b} :
      Conv1 g₁ g₂ → Conv1 f₁ f₂ → Conv1 (.comp g₁ f₁) (.comp g₂ f₂)
  | assoc {a b c d : Obj0} (h : RawTm1 Gen1 c d) (g : RawTm1 Gen1 b c) (f : RawTm1 Gen1 a b) :
      Conv1 (.comp (.comp h g) f) (.comp h (.comp g f))
  | idComp {a b : Obj0} (f : RawTm1 Gen1 a b) : Conv1 (.comp (.id b) f) f
  | compId {a b : Obj0} (f : RawTm1 Gen1 a b) : Conv1 (.comp f (.id a)) f

namespace RawTm1

/-- Constructive strictification of raw DHTT 1-cells into `Path1`. -/
def norm {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0} :
    RawTm1 Gen1 a b → Path1 Gen1 a b
  | .gen c₁ => Path1.single c₁
  | .id a => .id a
  | .comp g f => Path1.comp (norm g) (norm f)

/-- Reify a canonical `Path1` back into raw DHTT 1-cell syntax. -/
def ofPath {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0} :
    Path1 Gen1 a b → RawTm1 Gen1 a b
  | .id a => .id a
  | .cons s rest => .comp (ofPath rest) (.gen s)

/-- Soundness of `norm` with respect to `Conv1`. -/
theorem norm_sound {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    {f g : RawTm1 Gen1 a b} (h : Conv1 f g) : norm f = norm g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congComp _ _ ih₁ ih₂ => simp only [norm, ih₁, ih₂]
  | assoc h' g' f' => exact Path1.assoc (norm h') (norm g') (norm f')
  | idComp f' => exact Path1.id_comp (norm f')
  | compId f' => exact Path1.comp_id (norm f')

theorem ofPath_comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b c : Obj0}
    (g : Path1 Gen1 b c) (f : Path1 Gen1 a b) :
    Conv1 (ofPath (Path1.comp g f)) (.comp (ofPath g) (ofPath f)) := by
  induction f with
  | id _ =>
    exact Conv1.symm (Conv1.compId (ofPath g))
  | cons s rest ih =>
    exact Conv1.trans (Conv1.congComp (ih g) (Conv1.refl (.gen s)))
      (Conv1.assoc (ofPath g) (ofPath rest) (.gen s))

theorem conv_ofPath_norm {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    (f : RawTm1 Gen1 a b) : Conv1 (ofPath (norm f)) f := by
  induction f with
  | gen c₁ => exact Conv1.idComp (.gen c₁)
  | id a => exact Conv1.refl (.id a)
  | comp g f ihg ihf =>
    exact Conv1.trans (ofPath_comp (norm g) (norm f)) (Conv1.congComp ihg ihf)

/-- Completeness of `norm`: `norm f = norm g → Conv1 f g`. -/
theorem norm_complete {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type} {a b : Obj0}
    {f g : RawTm1 Gen1 a b} (h : norm f = norm g) : Conv1 f g := by
  have h1 : Conv1 f (ofPath (norm f)) := Conv1.symm (conv_ofPath_norm f)
  rw [h] at h1
  exact Conv1.trans h1 (conv_ofPath_norm g)

end RawTm1

/-! ## 2. Dimension 2: Whiskered Atomic 2-Generators & Canonical `Path2` -/

/-- A non-dependent whiskered atomic 2-generator `left ◁ gen ▷ right` between `s` and `r`. -/
structure AtomCore {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type)
    (s r : Obj0) where
  p₀ : Obj0
  q₀ : Obj0
  f₀ : Path1 Gen1 p₀ q₀
  g₀ : Path1 Gen1 p₀ q₀
  gen : Gen2 f₀ g₀
  left : Path1 Gen1 q₀ r
  right : Path1 Gen1 s p₀

namespace AtomCore

def src {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} (a : AtomCore Gen2 s r) : Path1 Gen1 s r :=
  Path1.comp a.left (Path1.comp a.f₀ a.right)

def tgt {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} (a : AtomCore Gen2 s r) : Path1 Gen1 s r :=
  Path1.comp a.left (Path1.comp a.g₀ a.right)

def whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') (a : AtomCore Gen2 s r) :
    AtomCore Gen2 s r' :=
  { a with left := Path1.comp h' a.left }

def whiskerR {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} (a : AtomCore Gen2 s r) (k' : Path1 Gen1 s' s) :
    AtomCore Gen2 s' r :=
  { a with right := Path1.comp a.right k' }

theorem whiskerL_src {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') (a : AtomCore Gen2 s r) :
    (a.whiskerL h').src = Path1.comp h' a.src :=
  Path1.assoc h' a.left (Path1.comp a.f₀ a.right)

theorem whiskerL_tgt {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') (a : AtomCore Gen2 s r) :
    (a.whiskerL h').tgt = Path1.comp h' a.tgt :=
  Path1.assoc h' a.left (Path1.comp a.g₀ a.right)

theorem whiskerR_src {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} (a : AtomCore Gen2 s r) (k' : Path1 Gen1 s' s) :
    (a.whiskerR k').src = Path1.comp a.src k' := by
  unfold whiskerR src
  rw [← Path1.assoc a.f₀ a.right k', ← Path1.assoc a.left (Path1.comp a.f₀ a.right) k']

theorem whiskerR_tgt {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} (a : AtomCore Gen2 s r) (k' : Path1 Gen1 s' s) :
    (a.whiskerR k').tgt = Path1.comp a.tgt k' := by
  unfold whiskerR tgt
  rw [← Path1.assoc a.g₀ a.right k', ← Path1.assoc a.left (Path1.comp a.g₀ a.right) k']

theorem id_whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} (a : AtomCore Gen2 s r) :
    a.whiskerL (.id r) = a := by
  cases a
  simp only [whiskerL, Path1.id_comp]

theorem whiskerR_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} (a : AtomCore Gen2 s r) :
    a.whiskerR (.id s) = a := rfl

theorem comp_whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' r'' : Obj0} (h₂ : Path1 Gen1 r' r'') (h₁ : Path1 Gen1 r r')
    (a : AtomCore Gen2 s r) :
    a.whiskerL (Path1.comp h₂ h₁) = (a.whiskerL h₁).whiskerL h₂ := by
  cases a
  simp only [whiskerL, Path1.assoc]

theorem whiskerR_comp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s'' s' s r : Obj0} (a : AtomCore Gen2 s r)
    (k₂ : Path1 Gen1 s' s) (k₁ : Path1 Gen1 s'' s') :
    a.whiskerR (Path1.comp k₂ k₁) = (a.whiskerR k₂).whiskerR k₁ := by
  cases a
  simp only [whiskerR, Path1.assoc]

theorem whisker_mid {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r r' : Obj0} (h' : Path1 Gen1 r r') (a : AtomCore Gen2 s r)
    (k' : Path1 Gen1 s' s) :
    (a.whiskerL h').whiskerR k' = (a.whiskerR k').whiskerL h' := rfl

end AtomCore

/-- Canonical quotient-free 2-cell carrier `Path2` of the free sesquicategory on
`(Gen1, Gen2)`. Proof irrelevance of `Eq` makes boundary equality proofs erase cleanly. -/
inductive Path2 {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type) :
    ∀ {s r : Obj0}, Path1 Gen1 s r → Path1 Gen1 s r → Type where
  | nil {s r : Obj0} {f g : Path1 Gen1 s r} (h : f = g) : Path2 Gen2 f g
  | cons {s r : Obj0} {f m : Path1 Gen1 s r} (a : AtomCore Gen2 s r)
      (hsrc : f = a.src) (rest : Path2 Gen2 a.tgt m) : Path2 Gen2 f m

namespace Path2

/-- Identity 2-cell `id₂(f)`. -/
def id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} (f : Path1 Gen1 s r) : Path2 Gen2 f f :=
  .nil rfl

/-- Embed a bare 2-cell generator `c₂ : Gen2 f g` as a length-1 `Path2`. -/
def single {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {p q : Obj0} {f g : Path1 Gen1 p q} (c₂ : Gen2 f g) : Path2 Gen2 f g :=
  .cons ⟨p, q, f, g, c₂, .id q, .id p⟩
    (by simp only [AtomCore.src, Path1.comp_id, Path1.id_comp])
    (.nil (by simp only [AtomCore.tgt, Path1.comp_id, Path1.id_comp]))

/-- Prepend a 1-cell equality onto the source of a `Path2`. -/
def prependEq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g m : Path1 Gen1 s r} (hfg : f = g) :
    Path2 Gen2 g m → Path2 Gen2 f m
  | .nil hgm => .nil (hfg.trans hgm)
  | .cons a hsrc rest => .cons a (hfg.trans hsrc) rest

@[simp] theorem prependEq_refl {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f m : Path1 Gen1 s r} (β : Path2 Gen2 f m) :
    prependEq (rfl : f = f) β = β := by
  cases β <;> rfl

theorem prependEq_prependEq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f₁ f₂ f₃ m : Path1 Gen1 s r}
    (h₁ : f₁ = f₂) (h₂ : f₂ = f₃) (β : Path2 Gen2 f₃ m) :
    prependEq h₁ (prependEq h₂ β) = prependEq (h₁.trans h₂) β := by
  cases β <;> rfl

/-- Vertical composition `β •₂ α`: execute `α : f ⇒ g`, then `β : g ⇒ m`. -/
def vcomp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g m : Path1 Gen1 s r}
    (β : Path2 Gen2 g m) : Path2 Gen2 f g → Path2 Gen2 f m
  | .nil hfg => prependEq hfg β
  | .cons a hsrc rest => .cons a hsrc (vcomp β rest)

theorem vcomp_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} (β : Path2 Gen2 f g) :
    vcomp β (id f) = β :=
  prependEq_refl β

theorem id_vcomp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g) :
    vcomp (id g) α = α := by
  induction α with
  | nil _ => rfl
  | cons a hsrc rest ih => simp only [vcomp, ih]

theorem vcomp_prependEq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f₁ f₂ g m : Path1 Gen1 s r}
    (h : f₁ = f₂) (γ : Path2 Gen2 g m) (β : Path2 Gen2 f₂ g) :
    vcomp γ (prependEq h β) = prependEq h (vcomp γ β) := by
  cases β with
  | nil h' => exact (prependEq_prependEq h h' γ).symm
  | cons _ _ _ => rfl

theorem vcomp_assoc {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g m n : Path1 Gen1 s r}
    (γ : Path2 Gen2 m n) (β : Path2 Gen2 g m) (α : Path2 Gen2 f g) :
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α) := by
  induction α with
  | nil h => exact (vcomp_prependEq h γ β).symm
  | cons a hsrc rest ih => simp only [vcomp, ih]

/-- Canonical `eqToHom₁` on `Path2` coincides with `Path2.nil`. -/
theorem eqToHom_eq_nil {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} (h : f = g) :
    (match g, h with | _, rfl => id (Gen2 := Gen2) f : Path2 Gen2 f g) = .nil h := by
  cases h; rfl

/-- Left whiskering `h' ◁₂ α` on `Path2`. -/
def whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') {f g : Path1 Gen1 s r} :
    Path2 Gen2 f g → Path2 Gen2 (Path1.comp h' f) (Path1.comp h' g)
  | .nil hfg => .nil (congrArg (Path1.comp h') hfg)
  | .cons a hsrc rest =>
      .cons (a.whiskerL h')
        ((congrArg (Path1.comp h') hsrc).trans (a.whiskerL_src h').symm)
        (prependEq (a.whiskerL_tgt h') (whiskerL h' rest))

/-- Right whiskering `α ▷₂ k'` on `Path2`. -/
def whiskerR {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g)
    (k' : Path1 Gen1 s' s) :
    Path2 Gen2 (Path1.comp f k') (Path1.comp g k') :=
  match α with
  | .nil hfg => .nil (congrArg (fun x => Path1.comp x k') hfg)
  | .cons a hsrc rest =>
      .cons (a.whiskerR k')
        ((congrArg (fun x => Path1.comp x k') hsrc).trans (a.whiskerR_src k').symm)
        (prependEq (a.whiskerR_tgt k') (whiskerR rest k'))

theorem whiskerL_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') (f : Path1 Gen1 s r) :
    whiskerL h' (id (Gen2 := Gen2) f) = id (Gen2 := Gen2) (Path1.comp h' f) := rfl

theorem whiskerR_id {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} (f : Path1 Gen1 s r) (k' : Path1 Gen1 s' s) :
    whiskerR (id (Gen2 := Gen2) f) k' = id (Gen2 := Gen2) (Path1.comp f k') := rfl

theorem whiskerL_prependEq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') {f₁ f₂ g : Path1 Gen1 s r}
    (p : f₁ = f₂) (β : Path2 Gen2 f₂ g) :
    whiskerL h' (prependEq p β) =
      prependEq (congrArg (Path1.comp h') p) (whiskerL h' β) := by
  cases β <;> rfl

theorem whiskerR_prependEq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} {f₁ f₂ g : Path1 Gen1 s r}
    (p : f₁ = f₂) (β : Path2 Gen2 f₂ g) (k' : Path1 Gen1 s' s) :
    whiskerR (prependEq p β) k' =
      prependEq (congrArg (fun x => Path1.comp x k') p) (whiskerR β k') := by
  cases β <;> rfl

theorem whiskerL_vcomp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' : Obj0} (h' : Path1 Gen1 r r') {f g m : Path1 Gen1 s r}
    (β : Path2 Gen2 g m) (α : Path2 Gen2 f g) :
    whiskerL h' (vcomp β α) = vcomp (whiskerL h' β) (whiskerL h' α) := by
  induction α with
  | nil p =>
    exact whiskerL_prependEq h' p β
  | cons a hsrc rest ih =>
    simp only [vcomp, whiskerL, ih, vcomp_prependEq]

theorem whiskerR_vcomp {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r : Obj0} {f g m : Path1 Gen1 s r}
    (β : Path2 Gen2 g m) (α : Path2 Gen2 f g) (k' : Path1 Gen1 s' s) :
    whiskerR (vcomp β α) k' = vcomp (whiskerR β k') (whiskerR α k') := by
  induction α with
  | nil p =>
    exact whiskerR_prependEq p β k'
  | cons a hsrc rest ih =>
    simp only [vcomp, whiskerR, ih, vcomp_prependEq]

/-- Helper congruence for `cons` across propositional equality of `AtomCore`. -/
theorem cons_atom_eq {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f m : Path1 Gen1 s r}
    {a₁ a₂ : AtomCore Gen2 s r} (ha : a₁ = a₂)
    (hsrc₁ : f = a₁.src) (hsrc₂ : f = a₂.src) (htgt : a₁.tgt = a₂.tgt)
    (rest₂ : Path2 Gen2 a₂.tgt m) :
    Path2.cons a₁ hsrc₁ (prependEq htgt rest₂) = Path2.cons a₂ hsrc₂ rest₂ := by
  cases ha
  simp only [prependEq_refl]

theorem id_whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g) :
    vcomp (.nil (Path1.id_comp g)) (whiskerL (.id r) α) =
      vcomp α (.nil (Path1.id_comp f)) := by
  induction α with
  | nil _ => rfl
  | cons a _ _ ih =>
    simp only [whiskerL, vcomp] at ih ⊢
    rw [vcomp_prependEq, ih, prependEq_prependEq]
    exact cons_atom_eq (AtomCore.id_whiskerL a) _ _ _ _

theorem whiskerR_id_law {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g) :
    vcomp (.nil (Path1.comp_id g)) (whiskerR α (.id s)) =
      vcomp α (.nil (Path1.comp_id f)) := by
  induction α with
  | nil _ => rfl
  | cons a _ _ ih =>
    simp only [whiskerR, vcomp] at ih ⊢
    rw [vcomp_prependEq, ih, prependEq_prependEq]
    exact cons_atom_eq (AtomCore.whiskerR_id a) _ _ _ _

/-- Symmetric congruence for `cons` across propositional equality of `AtomCore`. -/
theorem cons_atom_eq_both {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f m : Path1 Gen1 s r}
    {a₁ a₂ : AtomCore Gen2 s r} (ha : a₁ = a₂) {t : Path1 Gen1 s r}
    (hsrc₁ : f = a₁.src) (hsrc₂ : f = a₂.src)
    (ht₁ : a₁.tgt = t) (ht₂ : a₂.tgt = t)
    (rest : Path2 Gen2 t m) :
    Path2.cons a₁ hsrc₁ (prependEq ht₁ rest) =
      Path2.cons a₂ hsrc₂ (prependEq ht₂ rest) := by
  cases ha
  rfl

theorem comp_whiskerL {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r r' r'' : Obj0} (h₂ : Path1 Gen1 r' r'') (h₁ : Path1 Gen1 r r')
    {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g) :
    vcomp (.nil (Path1.assoc h₂ h₁ g)) (whiskerL (Path1.comp h₂ h₁) α) =
      vcomp (whiskerL h₂ (whiskerL h₁ α)) (.nil (Path1.assoc h₂ h₁ f)) := by
  induction α with
  | nil _ => rfl
  | cons a _ rest ih =>
    simp only [whiskerL, vcomp] at ih ⊢
    rw [vcomp_prependEq, ih, whiskerL_prependEq, prependEq_prependEq, prependEq_prependEq]
    exact cons_atom_eq_both (AtomCore.comp_whiskerL h₂ h₁ a) _ _ _ _
      (whiskerL h₂ (whiskerL h₁ rest))

theorem whiskerR_comp_law {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s'' s' s r : Obj0} {f g : Path1 Gen1 s r} (α : Path2 Gen2 f g)
    (k₂ : Path1 Gen1 s' s) (k₁ : Path1 Gen1 s'' s') :
    vcomp (.nil (Path1.assoc g k₂ k₁)) (whiskerR (whiskerR α k₂) k₁) =
      vcomp (whiskerR α (Path1.comp k₂ k₁)) (.nil (Path1.assoc f k₂ k₁)) := by
  induction α with
  | nil _ => rfl
  | cons a _ rest ih =>
    simp only [whiskerR, vcomp] at ih ⊢
    rw [whiskerR_prependEq, vcomp_prependEq, vcomp_prependEq, prependEq_prependEq,
        ih, prependEq_prependEq]
    exact cons_atom_eq_both (AtomCore.whiskerR_comp a k₂ k₁).symm _ _ _ _
      (whiskerR rest (Path1.comp k₂ k₁))

theorem whisker_mid {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s' s r r' : Obj0} (h' : Path1 Gen1 r r') {f g : Path1 Gen1 s r}
    (α : Path2 Gen2 f g) (k' : Path1 Gen1 s' s) :
    vcomp (.nil (Path1.assoc h' g k')) (whiskerR (whiskerL h' α) k') =
      vcomp (whiskerL h' (whiskerR α k')) (.nil (Path1.assoc h' f k')) := by
  induction α with
  | nil _ => rfl
  | cons a _ rest ih =>
    simp only [whiskerL, whiskerR, vcomp] at ih ⊢
    rw [whiskerR_prependEq, whiskerL_prependEq, vcomp_prependEq, vcomp_prependEq,
        prependEq_prependEq, ih, prependEq_prependEq, prependEq_prependEq]
    exact cons_atom_eq_both (AtomCore.whisker_mid h' a k') _ _ _ _
      (whiskerL h' (whiskerR rest k'))

/-- Number of atomic 2-generator steps in a `Path2`. -/
def length {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} : Path2 Gen2 f g → Nat
  | .nil _ => 0
  | .cons _ _ rest => 1 + length rest

end Path2

/-- Raw globular DHTT 2-cell terms `Hom²_A(f, g)` over `Path1`. -/
inductive RawTm2 {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    (Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type) :
    ∀ {s r : Obj0}, Path1 Gen1 s r → Path1 Gen1 s r → Type where
  | gen {p q : Obj0} {f g : Path1 Gen1 p q} (c₂ : Gen2 f g) : RawTm2 Gen2 f g
  | id {s r : Obj0} (f : Path1 Gen1 s r) : RawTm2 Gen2 f f
  | eq {s r : Obj0} {f g : Path1 Gen1 s r} (h : f = g) : RawTm2 Gen2 f g
  | vcomp {s r : Obj0} {f g m : Path1 Gen1 s r}
      (β : RawTm2 Gen2 g m) (α : RawTm2 Gen2 f g) : RawTm2 Gen2 f m
  | whiskerL {s r r' : Obj0} (h' : Path1 Gen1 r r') {f g : Path1 Gen1 s r}
      (α : RawTm2 Gen2 f g) : RawTm2 Gen2 (Path1.comp h' f) (Path1.comp h' g)
  | whiskerR {s' s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g)
      (k' : Path1 Gen1 s' s) : RawTm2 Gen2 (Path1.comp f k') (Path1.comp g k')

/-- 2-cell equational conversion `α ≡₂ β` in globular DHTT (sesquicategory laws). -/
inductive Conv2 {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type} :
    ∀ {s r : Obj0} {f g : Path1 Gen1 s r},
      RawTm2 Gen2 f g → RawTm2 Gen2 f g → Prop where
  | refl {s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) : Conv2 α α
  | symm {s r : Obj0} {f g : Path1 Gen1 s r} {α β : RawTm2 Gen2 f g} :
      Conv2 α β → Conv2 β α
  | trans {s r : Obj0} {f g : Path1 Gen1 s r} {α β γ : RawTm2 Gen2 f g} :
      Conv2 α β → Conv2 β γ → Conv2 α γ
  | congVcomp {s r : Obj0} {f g m : Path1 Gen1 s r}
      {β₁ β₂ : RawTm2 Gen2 g m} {α₁ α₂ : RawTm2 Gen2 f g} :
      Conv2 β₁ β₂ → Conv2 α₁ α₂ → Conv2 (.vcomp β₁ α₁) (.vcomp β₂ α₂)
  | congWhiskerL {s r r' : Obj0} (h' : Path1 Gen1 r r') {f g : Path1 Gen1 s r}
      {α₁ α₂ : RawTm2 Gen2 f g} :
      Conv2 α₁ α₂ → Conv2 (.whiskerL h' α₁) (.whiskerL h' α₂)
  | congWhiskerR {s' s r : Obj0} {f g : Path1 Gen1 s r}
      {α₁ α₂ : RawTm2 Gen2 f g} (k' : Path1 Gen1 s' s) :
      Conv2 α₁ α₂ → Conv2 (.whiskerR α₁ k') (.whiskerR α₂ k')
  | vcompAssoc {s r : Obj0} {f g m n : Path1 Gen1 s r}
      (γ : RawTm2 Gen2 m n) (β : RawTm2 Gen2 g m) (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp (.vcomp γ β) α) (.vcomp γ (.vcomp β α))
  | idVcomp {s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp (.id g) α) α
  | vcompId {s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp α (.id f)) α
  | whiskerLId {s r r' : Obj0} (h' : Path1 Gen1 r r') (f : Path1 Gen1 s r) :
      Conv2 (.whiskerL h' (.id f)) (.id (Path1.comp h' f))
  | whiskerLVcomp {s r r' : Obj0} (h' : Path1 Gen1 r r') {f g m : Path1 Gen1 s r}
      (β : RawTm2 Gen2 g m) (α : RawTm2 Gen2 f g) :
      Conv2 (.whiskerL h' (.vcomp β α)) (.vcomp (.whiskerL h' β) (.whiskerL h' α))
  | whiskerRId {s' s r : Obj0} (f : Path1 Gen1 s r) (k' : Path1 Gen1 s' s) :
      Conv2 (.whiskerR (.id f) k') (.id (Path1.comp f k'))
  | whiskerRVcomp {s' s r : Obj0} {f g m : Path1 Gen1 s r}
      (β : RawTm2 Gen2 g m) (α : RawTm2 Gen2 f g) (k' : Path1 Gen1 s' s) :
      Conv2 (.whiskerR (.vcomp β α) k') (.vcomp (.whiskerR β k') (.whiskerR α k'))
  | idWhiskerL {s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp (.eq (Path1.id_comp g)) (.whiskerL (.id r) α))
            (.vcomp α (.eq (Path1.id_comp f)))
  | whiskerRIdLaw {s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp (.eq (Path1.comp_id g)) (.whiskerR α (.id s)))
            (.vcomp α (.eq (Path1.comp_id f)))
  | compWhiskerL {s r r' r'' : Obj0} (h₂ : Path1 Gen1 r' r'') (h₁ : Path1 Gen1 r r')
      {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g) :
      Conv2 (.vcomp (.eq (Path1.assoc h₂ h₁ g)) (.whiskerL (Path1.comp h₂ h₁) α))
            (.vcomp (.whiskerL h₂ (.whiskerL h₁ α)) (.eq (Path1.assoc h₂ h₁ f)))
  | whiskerRCompLaw {s'' s' s r : Obj0} {f g : Path1 Gen1 s r} (α : RawTm2 Gen2 f g)
      (k₂ : Path1 Gen1 s' s) (k₁ : Path1 Gen1 s'' s') :
      Conv2 (.vcomp (.eq (Path1.assoc g k₂ k₁)) (.whiskerR (.whiskerR α k₂) k₁))
            (.vcomp (.whiskerR α (Path1.comp k₂ k₁)) (.eq (Path1.assoc f k₂ k₁)))
  | whiskerMid {s' s r r' : Obj0} (h' : Path1 Gen1 r r') {f g : Path1 Gen1 s r}
      (α : RawTm2 Gen2 f g) (k' : Path1 Gen1 s' s) :
      Conv2 (.vcomp (.eq (Path1.assoc h' g k')) (.whiskerR (.whiskerL h' α) k'))
            (.vcomp (.whiskerL h' (.whiskerR α k')) (.eq (Path1.assoc h' f k')))

namespace RawTm2

/-- Constructive strictification of raw DHTT 2-cells into canonical `Path2`. -/
def norm {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} : RawTm2 Gen2 f g → Path2 Gen2 f g
  | .gen c₂ => Path2.single c₂
  | .id f => Path2.id f
  | .eq h => .nil h
  | .vcomp β α => Path2.vcomp (norm β) (norm α)
  | .whiskerL h' α => Path2.whiskerL h' (norm α)
  | .whiskerR α k' => Path2.whiskerR (norm α) k'

/-- Soundness of 2-cell strictification `RawTm2.norm` with respect to `Conv2`. -/
theorem norm_sound {Obj0 : Type} {Gen1 : Obj0 → Obj0 → Type}
    {Gen2 : ∀ ⦃p q : Obj0⦄, Path1 Gen1 p q → Path1 Gen1 p q → Type}
    {s r : Obj0} {f g : Path1 Gen1 s r} {α β : RawTm2 Gen2 f g}
    (h : Conv2 α β) : norm α = norm β := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congVcomp _ _ ih₁ ih₂ => simp only [norm, ih₁, ih₂]
  | congWhiskerL _ _ ih => simp only [norm, ih]
  | congWhiskerR _ _ ih => simp only [norm, ih]
  | vcompAssoc γ β α => exact Path2.vcomp_assoc (norm γ) (norm β) (norm α)
  | idVcomp α => exact Path2.id_vcomp (norm α)
  | vcompId α => exact Path2.vcomp_id (norm α)
  | whiskerLId h' f => exact Path2.whiskerL_id h' f
  | whiskerLVcomp h' β α => exact Path2.whiskerL_vcomp h' (norm β) (norm α)
  | whiskerRId f k' => exact Path2.whiskerR_id f k'
  | whiskerRVcomp β α k' => exact Path2.whiskerR_vcomp (norm β) (norm α) k'
  | idWhiskerL α => exact Path2.id_whiskerL (norm α)
  | whiskerRIdLaw α => exact Path2.whiskerR_id_law (norm α)
  | compWhiskerL h₂ h₁ α => exact Path2.comp_whiskerL h₂ h₁ (norm α)
  | whiskerRCompLaw α k₂ k₁ => exact Path2.whiskerR_comp_law (norm α) k₂ k₁
  | whiskerMid h' α k' => exact Path2.whisker_mid h' (norm α) k'

end RawTm2

/-! ## 3. Graded Directed 3-Computad `Computad3` -/

/-- A **Graded Directed 3-Computad** `Ξ` over a DHTT type `A`:
crystal 0-cells with entropy `ε`, directed 1-generators obeying the hetero-mass law
and `Δ_min(1) = 1`, directed 2-generators obeying 1-bidegree `shift` migration and
`Δ_min(2) = 1` (with 2-surface bidegree `surfDeg` and optional Koszul parity), and
directed 3-generators obeying 2-surface `shift` migration and `Δ_min(3) = 1`. -/
structure Computad3 where
  Obj0 : Type
  entropy : Obj0 → Nat

  Gen1 : Obj0 → Obj0 → Type
  deg1Gen : ∀ ⦃a b : Obj0⦄, Gen1 a b → Bidegree
  mass1_law : ∀ {a b : Obj0} (c₁ : Gen1 a b),
    entropy b = entropy a + (deg1Gen c₁).mass
  floor1_law : ∀ {a b : Obj0} (c₁ : Gen1 a b),
    deltaMin 1 ≤ (deg1Gen c₁).mass

  Gen2 : ∀ ⦃a b : Obj0⦄, Path1 Gen1 a b → Path1 Gen1 a b → Type
  shift2Gen : ∀ ⦃a b : Obj0⦄ ⦃f g : Path1 Gen1 a b⦄, Gen2 f g → Nat
  surf2Gen : ∀ ⦃a b : Obj0⦄ ⦃f g : Path1 Gen1 a b⦄, Gen2 f g → Bidegree
  parity2Gen : ∀ ⦃a b : Obj0⦄ ⦃f g : Path1 Gen1 a b⦄, Gen2 f g → Bool
  bound2_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b} (c₂ : Gen2 f g),
    shift2Gen c₂ ≤ (Path1.deg deg1Gen f).pos
  shift2_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b} (c₂ : Gen2 f g),
    Path1.deg deg1Gen g = Bidegree.shift (shift2Gen c₂) (Path1.deg deg1Gen f)
  floor2_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b} (c₂ : Gen2 f g),
    deltaMin 2 ≤ shift2Gen c₂

  Gen3 : ∀ ⦃a b : Obj0⦄ ⦃f g : Path1 Gen1 a b⦄,
    Path2 Gen2 f g → Path2 Gen2 f g → Type
  shift3Gen : ∀ ⦃a b : Obj0⦄ ⦃f g : Path1 Gen1 a b⦄
    ⦃α β : Path2 Gen2 f g⦄, Gen3 α β → Nat
  floor3_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b}
    {α β : Path2 Gen2 f g} (c₃ : Gen3 α β),
    deltaMin 3 ≤ shift3Gen c₃

namespace Computad3

/-- Abbreviate 1-cell paths of `Ξ`. -/
abbrev Cell1 (Ξ : Computad3) (a b : Ξ.Obj0) : Type := Path1 Ξ.Gen1 a b

/-- Abbreviate 2-cell paths of `Ξ`. -/
abbrev Cell2 (Ξ : Computad3) {a b : Ξ.Obj0} (f g : Ξ.Cell1 a b) : Type :=
  Path2 Ξ.Gen2 f g

/-- 1-cell bidegree of a path `f : Cell1 a b`. -/
def deg1 (Ξ : Computad3) {a b : Ξ.Obj0} (f : Ξ.Cell1 a b) : Bidegree :=
  Path1.deg Ξ.deg1Gen f

/-- **1-Cell Hetero-Mass Theorem**: every 1-cell path `f : a → b` bridges the
crystal entropies of `a` and `b` by `mass(deg1 f)`. -/
theorem cell1_entropy_law (Ξ : Computad3) {a b : Ξ.Obj0} (f : Ξ.Cell1 a b) :
    Ξ.entropy b = Ξ.entropy a + (Ξ.deg1 f).mass := by
  induction f with
  | id _ =>
    simp only [deg1, Path1.deg_id, Bidegree.mass_zero, Nat.add_zero]
  | cons s rest ih =>
    have hs := Ξ.mass1_law s
    have hm := Bidegree.mass_add (Path1.deg Ξ.deg1Gen rest) (Ξ.deg1Gen s)
    unfold deg1 at ih ⊢
    simp only [Path1.deg]
    omega

/-- **Iso-Mass Globularity Corollary**: any two parallel 1-cells `f, g : a → b`
automatically share the exact same total bidegree mass `ε(b) - ε(a)`. -/
theorem parallel_cell1_iso_mass (Ξ : Computad3) {a b : Ξ.Obj0}
    (f g : Ξ.Cell1 a b) : (Ξ.deg1 f).mass = (Ξ.deg1 g).mass := by
  have hf := Ξ.cell1_entropy_law f
  have hg := Ξ.cell1_entropy_law g
  omega

/-- 1-bidegree shift budget of an `AtomCore`. -/
def atomShift (Ξ : Computad3) {s r : Ξ.Obj0} (a : AtomCore Ξ.Gen2 s r) : Nat :=
  Ξ.shift2Gen a.gen

/-- 2-surface bidegree of an `AtomCore`. -/
def atomSurf (Ξ : Computad3) {s r : Ξ.Obj0} (a : AtomCore Ξ.Gen2 s r) : Bidegree :=
  Ξ.surf2Gen a.gen

/-- Koszul parity of an `AtomCore`. -/
def atomParity (Ξ : Computad3) {s r : Ξ.Obj0} (a : AtomCore Ξ.Gen2 s r) : Bool :=
  Ξ.parity2Gen a.gen

theorem atom_bound_law (Ξ : Computad3) {s r : Ξ.Obj0} (a : AtomCore Ξ.Gen2 s r) :
    Ξ.atomShift a ≤ (Ξ.deg1 a.src).pos := by
  have hb := Ξ.bound2_law a.gen
  unfold deg1 AtomCore.src
  rw [Path1.deg_comp, Path1.deg_comp]
  simp only [Bidegree.add_pos]
  unfold atomShift
  omega

theorem atom_shift_law (Ξ : Computad3) {s r : Ξ.Obj0} (a : AtomCore Ξ.Gen2 s r) :
    Ξ.deg1 a.tgt = Bidegree.shift (Ξ.atomShift a) (Ξ.deg1 a.src) := by
  have hb := Ξ.bound2_law a.gen
  have hs := Ξ.shift2_law a.gen
  unfold deg1 AtomCore.src AtomCore.tgt atomShift
  rw [Path1.deg_comp, Path1.deg_comp, Path1.deg_comp, Path1.deg_comp, hs]
  have hb' : Ξ.shift2Gen a.gen ≤
      (Path1.deg Ξ.deg1Gen a.f₀ + Path1.deg Ξ.deg1Gen a.right).pos := by
    simp only [Bidegree.add_pos]; omega
  rw [Bidegree.shift_add_left _ _ _ hb, Bidegree.shift_add_right _ _ _ hb']

/-- 1-bidegree phase-shift budget `Δ(α)` of a 2-cell `α : f ⇒ g`. -/
def shift2 (Ξ : Computad3) {s r : Ξ.Obj0} {f g : Ξ.Cell1 s r} :
    Ξ.Cell2 f g → Nat
  | .nil _ => 0
  | .cons a _ rest => Ξ.atomShift a + shift2 Ξ rest

/-- 2-surface bidegree `e(α)` of a 2-cell `α : f ⇒ g`. -/
def surf2 (Ξ : Computad3) {s r : Ξ.Obj0} {f g : Ξ.Cell1 s r} :
    Ξ.Cell2 f g → Bidegree
  | .nil _ => 0
  | .cons a _ rest => surf2 Ξ rest + Ξ.atomSurf a

/-- Koszul `ℤ/2`-parity `|α|` of a 2-cell `α : f ⇒ g`. -/
def parity2 (Ξ : Computad3) {s r : Ξ.Obj0} {f g : Ξ.Cell1 s r} :
    Ξ.Cell2 f g → Bool
  | .nil _ => false
  | .cons a _ rest => xor (Ξ.atomParity a) (parity2 Ξ rest)

@[simp] theorem shift2_prependEq (Ξ : Computad3) {s r : Ξ.Obj0}
    {f₁ f₂ g : Ξ.Cell1 s r} (p : f₁ = f₂) (β : Ξ.Cell2 f₂ g) :
    Ξ.shift2 (Path2.prependEq p β) = Ξ.shift2 β := by
  cases β <;> rfl

@[simp] theorem surf2_prependEq (Ξ : Computad3) {s r : Ξ.Obj0}
    {f₁ f₂ g : Ξ.Cell1 s r} (p : f₁ = f₂) (β : Ξ.Cell2 f₂ g) :
    Ξ.surf2 (Path2.prependEq p β) = Ξ.surf2 β := by
  cases β <;> rfl

@[simp] theorem parity2_prependEq (Ξ : Computad3) {s r : Ξ.Obj0}
    {f₁ f₂ g : Ξ.Cell1 s r} (p : f₁ = f₂) (β : Ξ.Cell2 f₂ g) :
    Ξ.parity2 (Path2.prependEq p β) = Ξ.parity2 β := by
  cases β <;> rfl

theorem shift2_vcomp (Ξ : Computad3) {s r : Ξ.Obj0} {f g m : Ξ.Cell1 s r}
    (β : Ξ.Cell2 g m) (α : Ξ.Cell2 f g) :
    Ξ.shift2 (Path2.vcomp β α) = Ξ.shift2 α + Ξ.shift2 β := by
  induction α with
  | nil p =>
    simp only [Path2.vcomp, shift2_prependEq, shift2, Nat.zero_add]
  | cons a _ rest ih =>
    simp only [Path2.vcomp, shift2, ih, Nat.add_assoc]

theorem surf2_vcomp (Ξ : Computad3) {s r : Ξ.Obj0} {f g m : Ξ.Cell1 s r}
    (β : Ξ.Cell2 g m) (α : Ξ.Cell2 f g) :
    Ξ.surf2 (Path2.vcomp β α) = Ξ.surf2 β + Ξ.surf2 α := by
  induction α with
  | nil p =>
    simp only [Path2.vcomp, surf2_prependEq, surf2, Bidegree.add_zero]
  | cons a _ rest ih =>
    simp only [Path2.vcomp, surf2, ih, Bidegree.add_assoc]

theorem parity2_vcomp (Ξ : Computad3) {s r : Ξ.Obj0} {f g m : Ξ.Cell1 s r}
    (β : Ξ.Cell2 g m) (α : Ξ.Cell2 f g) :
    Ξ.parity2 (Path2.vcomp β α) = xor (Ξ.parity2 α) (Ξ.parity2 β) := by
  induction α with
  | nil p =>
    simp only [Path2.vcomp, parity2_prependEq, parity2, Bool.false_bne]
  | cons a _ rest ih =>
    simp only [Path2.vcomp, parity2, ih, Bool.bne_assoc]

@[simp] theorem shift2_whiskerL (Ξ : Computad3) {s r r' : Ξ.Obj0}
    (h' : Ξ.Cell1 r r') {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) :
    Ξ.shift2 (Path2.whiskerL h' α) = Ξ.shift2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerL, shift2, shift2_prependEq, ih]
    rfl

@[simp] theorem shift2_whiskerR (Ξ : Computad3) {s' s r : Ξ.Obj0}
    {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) (k' : Ξ.Cell1 s' s) :
    Ξ.shift2 (Path2.whiskerR α k') = Ξ.shift2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerR, shift2, shift2_prependEq, ih]
    rfl

@[simp] theorem surf2_whiskerL (Ξ : Computad3) {s r r' : Ξ.Obj0}
    (h' : Ξ.Cell1 r r') {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) :
    Ξ.surf2 (Path2.whiskerL h' α) = Ξ.surf2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerL, surf2, surf2_prependEq, ih]
    rfl

@[simp] theorem surf2_whiskerR (Ξ : Computad3) {s' s r : Ξ.Obj0}
    {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) (k' : Ξ.Cell1 s' s) :
    Ξ.surf2 (Path2.whiskerR α k') = Ξ.surf2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerR, surf2, surf2_prependEq, ih]
    rfl

@[simp] theorem parity2_whiskerL (Ξ : Computad3) {s r r' : Ξ.Obj0}
    (h' : Ξ.Cell1 r r') {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) :
    Ξ.parity2 (Path2.whiskerL h' α) = Ξ.parity2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerL, parity2, parity2_prependEq, ih]
    rfl

@[simp] theorem parity2_whiskerR (Ξ : Computad3) {s' s r : Ξ.Obj0}
    {f g : Ξ.Cell1 s r} (α : Ξ.Cell2 f g) (k' : Ξ.Cell1 s' s) :
    Ξ.parity2 (Path2.whiskerR α k') = Ξ.parity2 α := by
  induction α with
  | nil _ => rfl
  | cons _ _ _ ih =>
    simp only [Path2.whiskerR, parity2, parity2_prependEq, ih]
    rfl

/-- **2-Cell Phase-Shift Theorem**: every 2-cell `α : f ⇒ g` satisfies
`Δ(α) ≤ (deg1 f)⁺` and `deg1 g = 𝒮_{Δ(α)}(deg1 f)`. -/
theorem cell2_phase_shift (Ξ : Computad3) {s r : Ξ.Obj0} {f g : Ξ.Cell1 s r}
    (α : Ξ.Cell2 f g) :
    Ξ.shift2 α ≤ (Ξ.deg1 f).pos ∧
    Ξ.deg1 g = Bidegree.shift (Ξ.shift2 α) (Ξ.deg1 f) := by
  induction α with
  | nil h =>
    subst h
    exact ⟨Nat.zero_le _, (Bidegree.shift_zero _).symm⟩
  | cons a hsrc _ ih =>
    obtain ⟨hrest_b, hrest_s⟩ := ih
    have ha_b := Ξ.atom_bound_law a
    have ha_s := Ξ.atom_shift_law a
    rw [← hsrc] at ha_b ha_s
    rw [ha_s] at hrest_b hrest_s
    simp only [Bidegree.shift_pos] at hrest_b
    constructor
    · simp only [shift2]; omega
    · rw [hrest_s, Bidegree.shift_shift']
      rfl

/-- **Parallel 2-Cell Shift Uniqueness**: any two parallel 2-cells `α, β : f ⇒ g`
automatically have the exact same 1-bidegree shift budget `Δ(α) = Δ(β)`. -/
theorem parallel_cell2_shift_eq (Ξ : Computad3) {s r : Ξ.Obj0} {f g : Ξ.Cell1 s r}
    (α β : Ξ.Cell2 f g) : Ξ.shift2 α = Ξ.shift2 β := by
  have hα := (Ξ.cell2_phase_shift α).2
  have hβ := (Ξ.cell2_phase_shift β).2
  exact Bidegree.shift_inj (hα.symm.trans hβ)

end Computad3

/-- Well-graded 3-generator constraints on a `Computad3`: each 3-generator `c₃ : α ⇛ β`
shifts the 2-surface bidegree `e(β) = 𝒮_{Γ(c₃)}(e(α))` within `e(α)⁺` and preserves parity. -/
structure GradedComputad3 extends Computad3 where
  bound3_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b}
    {α β : Path2 Gen2 f g} (c₃ : Gen3 α β),
    shift3Gen c₃ ≤ (toComputad3.surf2 α).pos
  shift3_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b}
    {α β : Path2 Gen2 f g} (c₃ : Gen3 α β),
    toComputad3.surf2 β = Bidegree.shift (shift3Gen c₃) (toComputad3.surf2 α)
  parity3_law : ∀ {a b : Obj0} {f g : Path1 Gen1 a b}
    {α β : Path2 Gen2 f g} (_c₃ : Gen3 α β),
    toComputad3.parity2 α = toComputad3.parity2 β

end TriDHTT
