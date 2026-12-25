/-
  TriDHTT — Indexed Strict 2-Categories & `2Cat_ps` Gray-Category (`Type 0`)
  Constructs:
  1. `Strict2Functor A B`: strict 2-functors between `Strict2Cat`s with strictly
     associative and strictly unital composition (`rfl`).
  2. `Strict2PsNat F G`: pseudonatural transformations between strict 2-functors.
  3. `Strict2Mod θ η`: modifications between pseudonatural transformations.
  4. `PsNat2Cat A B : Strict2Cat`: the strict 2-category of strict 2-functors,
     pseudonatural transformations, and modifications.
  5. `indexedGray {I : Type} (K : I → Strict2Cat) : GrayCategory`: the `Type 0`
     Gray-category on an indexed family of strict 2-categories with canonical
     Gray interchanger `Σ_{β, α}.app x := β.natHom (α.app x)` satisfying all
     nine Gray axioms (G1)–(G9).
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Strict2Cat
import TriDHTT.GrayCategory

set_option autoImplicit false

namespace TriDHTT

/-! ## 0. Helper Lemmas for `Strict2Cat` -/

private theorem eqToHom₂_vcomp_left (B : Strict2Cat) {a b : B.Obj}
    {f g h : B.Hom a b} (p : g = h) (q : f = g) :
    B.vcomp (B.eqToHom₂ p) (B.eqToHom₂ q) = B.eqToHom₂ (q.trans p) := by
  cases p; cases q; exact B.id_vcomp (B.id₂ f)

private theorem eqToHom₂_vcomp_assoc (B : Strict2Cat) {a b : B.Obj}
    {f g h k : B.Hom a b} (p : h = k) (q : g = h) (α : B.Hom2 f g) :
    B.vcomp (B.eqToHom₂ p) (B.vcomp (B.eqToHom₂ q) α) = B.vcomp (B.eqToHom₂ (q.trans p)) α := by
  rw [← B.vcomp_assoc, eqToHom₂_vcomp_left]

private theorem eqToHom₂_symm_left (B : Strict2Cat) {a b : B.Obj}
    {f g : B.Hom a b} (p : f = g) :
    B.vcomp (B.eqToHom₂ p.symm) (B.eqToHom₂ p) = B.id₂ f := by
  cases p; exact B.id_vcomp (B.id₂ f)

private theorem eqToHom₂_symm_right (B : Strict2Cat) {a b : B.Obj}
    {f g : B.Hom a b} (p : f = g) :
    B.vcomp (B.eqToHom₂ p) (B.eqToHom₂ p.symm) = B.id₂ g := by
  cases p; exact B.id_vcomp (B.id₂ f)

private theorem hcomp_eqToHom₂_id (B : Strict2Cat) {a b c : B.Obj}
    {g₁ g₂ : B.Hom b c} (p : g₁ = g₂) (f : B.Hom a b) :
    B.hcomp (B.eqToHom₂ p) (B.id₂ f) = B.eqToHom₂ (congrArg (fun x => B.comp₁ x f) p) := by
  cases p; exact B.hcomp_id g₁ f

private theorem hcomp_id_eqToHom₂ (B : Strict2Cat) {a b c : B.Obj}
    (g : B.Hom b c) {f₁ f₂ : B.Hom a b} (p : f₁ = f₂) :
    B.hcomp (B.id₂ g) (B.eqToHom₂ p) = B.eqToHom₂ (congrArg (B.comp₁ g) p) := by
  cases p; exact B.hcomp_id g f₁

private theorem hcomp_id_vcomp (B : Strict2Cat) {a b c : B.Obj}
    (g : B.Hom b c) {f₁ f₂ f₃ : B.Hom a b} (β : B.Hom2 f₂ f₃) (α : B.Hom2 f₁ f₂) :
    B.hcomp (B.id₂ g) (B.vcomp β α) = B.vcomp (B.hcomp (B.id₂ g) β) (B.hcomp (B.id₂ g) α) := by
  rw [B.interchange, B.id_vcomp]

private theorem hcomp_vcomp_id (B : Strict2Cat) {a b c : B.Obj}
    {g₁ g₂ g₃ : B.Hom b c} (β : B.Hom2 g₂ g₃) (α : B.Hom2 g₁ g₂) (f : B.Hom a b) :
    B.hcomp (B.vcomp β α) (B.id₂ f) = B.vcomp (B.hcomp β (B.id₂ f)) (B.hcomp α (B.id₂ f)) := by
  rw [B.interchange, B.id_vcomp]



/-! ## 1. Strict 2-Functors -/

/-- A **strict 2-functor** between strict 2-categories `A` and `B`. -/
structure Strict2Functor (A B : Strict2Cat) where
  mapObj : A.Obj → B.Obj
  mapHom : ∀ {a b : A.Obj}, A.Hom a b → B.Hom (mapObj a) (mapObj b)
  mapHom2 : ∀ {a b : A.Obj} {f g : A.Hom a b}, A.Hom2 f g → B.Hom2 (mapHom f) (mapHom g)
  map_id₁ : ∀ (a : A.Obj), mapHom (A.id₁ a) = B.id₁ (mapObj a)
  map_comp₁ : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
    mapHom (A.comp₁ g f) = B.comp₁ (mapHom g) (mapHom f)
  map_id₂ : ∀ {a b : A.Obj} (f : A.Hom a b),
    mapHom2 (A.id₂ f) = B.id₂ (mapHom f)
  map_vcomp : ∀ {a b : A.Obj} {f g h : A.Hom a b}
    (β : A.Hom2 g h) (α : A.Hom2 f g),
    mapHom2 (A.vcomp β α) = B.vcomp (mapHom2 β) (mapHom2 α)
  map_hcomp : ∀ {a b c : A.Obj} {g₁ g₂ : A.Hom b c} {f₁ f₂ : A.Hom a b}
    (β : A.Hom2 g₁ g₂) (α : A.Hom2 f₁ f₂),
    mapHom2 (A.hcomp β α) =
      B.vcomp (B.eqToHom₂ (map_comp₁ g₂ f₂).symm)
        (B.vcomp (B.hcomp (mapHom2 β) (mapHom2 α)) (B.eqToHom₂ (map_comp₁ g₁ f₁)))

namespace Strict2Functor

theorem map_eqToHom₂ {A B : Strict2Cat} (F : Strict2Functor A B)
    {a b : A.Obj} {f g : A.Hom a b} (p : f = g) :
    F.mapHom2 (A.eqToHom₂ p) = B.eqToHom₂ (congrArg F.mapHom p) := by
  cases p; exact F.map_id₂ f

/-- Identity strict 2-functor. -/
def id (A : Strict2Cat) : Strict2Functor A A where
  mapObj a := a
  mapHom f := f
  mapHom2 α := α
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp β α := by
    simp only [Strict2CatCore.eqToHom₂_refl, A.id_vcomp, A.vcomp_id]

/-- Composition of strict 2-functors (strictly associative and unital!). -/
def comp {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) :
    Strict2Functor A C where
  mapObj a := G.mapObj (F.mapObj a)
  mapHom f := G.mapHom (F.mapHom f)
  mapHom2 α := G.mapHom2 (F.mapHom2 α)
  map_id₁ a := (congrArg G.mapHom (F.map_id₁ a)).trans (G.map_id₁ (F.mapObj a))
  map_comp₁ g f := (congrArg G.mapHom (F.map_comp₁ g f)).trans (G.map_comp₁ (F.mapHom g) (F.mapHom f))
  map_id₂ f := (congrArg G.mapHom2 (F.map_id₂ f)).trans (G.map_id₂ (F.mapHom f))
  map_vcomp β α := (congrArg G.mapHom2 (F.map_vcomp β α)).trans (G.map_vcomp (F.mapHom2 β) (F.mapHom2 α))
  map_hcomp β α := by
    rw [F.map_hcomp, G.map_vcomp, G.map_vcomp, G.map_hcomp, G.map_eqToHom₂, G.map_eqToHom₂]
    simp only [C.vcomp_assoc, eqToHom₂_vcomp_left]
    rw [← C.vcomp_assoc (C.eqToHom₂ _), eqToHom₂_vcomp_left]

theorem id_comp {A B : Strict2Cat} (F : Strict2Functor A B) :
    comp (id B) F = F := rfl

theorem comp_id {A B : Strict2Cat} (F : Strict2Functor A B) :
    comp F (id A) = F := rfl

theorem comp_assoc {A B C D : Strict2Cat}
    (H : Strict2Functor C D) (G : Strict2Functor B C) (F : Strict2Functor A B) :
    comp (comp H G) F = comp H (comp G F) := rfl

end Strict2Functor

/-! ## 2. Pseudonatural Transformations Between Strict 2-Functors -/

/-- A **pseudonatural transformation** `θ : F ⇒ G` between strict 2-functors `F, G : A → B`. -/
structure Strict2PsNat {A B : Strict2Cat} (F G : Strict2Functor A B) where
  app : ∀ (a : A.Obj), B.Hom (F.mapObj a) (G.mapObj a)
  natHom : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.Hom2 (B.comp₁ (app b) (F.mapHom f)) (B.comp₁ (G.mapHom f) (app a))
  natInv : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.Hom2 (B.comp₁ (G.mapHom f) (app a)) (B.comp₁ (app b) (F.mapHom f))
  nat_inv_hom : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.vcomp (natInv f) (natHom f) = B.id₂ (B.comp₁ (app b) (F.mapHom f))
  nat_hom_inv : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.vcomp (natHom f) (natInv f) = B.id₂ (B.comp₁ (G.mapHom f) (app a))
  nat_naturality : ∀ {a b : A.Obj} {f g : A.Hom a b} (α : A.Hom2 f g),
    B.vcomp (natHom g) (B.hcomp (B.id₂ (app b)) (F.mapHom2 α)) =
      B.vcomp (B.hcomp (G.mapHom2 α) (B.id₂ (app a))) (natHom f)
  nat_id : ∀ (a : A.Obj),
    B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (app a)) (G.map_id₁ a)).trans (B.id_comp₁ (app a))))
      (B.vcomp (natHom (A.id₁ a))
        (B.eqToHom₂ ((congrArg (B.comp₁ (app a)) (F.map_id₁ a)).trans (B.comp₁_id (app a))).symm)) =
    B.id₂ (app a)
  nat_comp : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
    B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (app a))))
      (B.vcomp (natHom (A.comp₁ g f))
        (B.eqToHom₂ ((B.assoc₁ (app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (app c)) (F.map_comp₁ g f).symm)))) =
    B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (natHom f))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (app b) (F.mapHom f)))
        (B.hcomp (natHom g) (B.id₂ (F.mapHom f))))

namespace Strict2PsNat

/-- Extensionality for `Strict2PsNat`: equality of `app` and (transported) `natHom` suffices,
since `natInv` is uniquely determined as a two-sided inverse. -/
theorem ext {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G}
    (happ : ∀ a, θ.app a = η.app a)
    (hnat : ∀ {a b : A.Obj} (f : A.Hom a b),
      B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (G.mapHom f)) (happ a)))
        (B.vcomp (θ.natHom f) (B.eqToHom₂ (congrArg (fun x => B.comp₁ x (F.mapHom f)) (happ b).symm))) =
      η.natHom f) :
    θ = η := by
  have happ' : θ.app = η.app := funext happ
  cases θ with | mk app₁ natHom₁ natInv₁ ih₁ hi₁ nn₁ ni₁ nc₁ =>
  cases η with | mk app₂ natHom₂ natInv₂ ih₂ hi₂ nn₂ ni₂ nc₂ =>
  dsimp only at happ' happ hnat
  subst happ'
  have hnat' : @natHom₁ = @natHom₂ := by
    funext a b f
    have h := hnat f
    simp only [Strict2CatCore.eqToHom₂_refl, B.id_vcomp, B.vcomp_id] at h
    exact h
  subst hnat'
  have hinv' : @natInv₁ = @natInv₂ := by
    funext a b f
    calc natInv₁ f
        = B.vcomp (natInv₁ f) (B.id₂ _) := (B.vcomp_id _).symm
      _ = B.vcomp (natInv₁ f) (B.vcomp (natHom₁ f) (natInv₂ f)) := by rw [hi₂ f]
      _ = B.vcomp (B.vcomp (natInv₁ f) (natHom₁ f)) (natInv₂ f) := (B.vcomp_assoc _ _ _).symm
      _ = B.vcomp (B.id₂ _) (natInv₂ f) := by rw [ih₁ f]
      _ = natInv₂ f := B.id_vcomp _
  subst hinv'
  rfl

/-- Identity pseudonatural transformation `id_F : F ⇒ F`. -/
def id {A B : Strict2Cat} (F : Strict2Functor A B) : Strict2PsNat F F where
  app a := B.id₁ (F.mapObj a)
  natHom f := B.eqToHom₂ ((B.id_comp₁ (F.mapHom f)).trans (B.comp₁_id (F.mapHom f)).symm)
  natInv f := B.eqToHom₂ ((B.comp₁_id (F.mapHom f)).trans (B.id_comp₁ (F.mapHom f)).symm)
  nat_inv_hom f := by
    rw [eqToHom₂_vcomp_left]
    rfl
  nat_hom_inv f := by
    rw [eqToHom₂_vcomp_left]
    rfl
  nat_naturality α := by
    have hL' := B.id_hcomp (F.mapHom2 α)
    have hR' := B.hcomp_id_right (F.mapHom2 α)
    -- `id_hcomp` says: `vcomp (eqToHom₂ (id_comp₁ _)) (hcomp (id₂ id₁) β) = vcomp β (eqToHom₂ (id_comp₁ _))`
    -- `hcomp_id_right` says: `vcomp (eqToHom₂ (comp₁_id _)) (hcomp β (id₂ id₁)) = vcomp β (eqToHom₂ (comp₁_id _))`
    have h1 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id (F.mapHom _)).symm) z) hL'
    rw [← B.vcomp_assoc, eqToHom₂_vcomp_left] at h1
    have h2 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id (F.mapHom _)).symm) z) hR'
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at h2
    rw [h1, h2]
    simp only [B.vcomp_assoc, eqToHom₂_vcomp_left]
  nat_id a := by
    rw [eqToHom₂_vcomp_left, eqToHom₂_vcomp_left]
    rfl
  nat_comp g f := by
    rw [eqToHom₂_vcomp_left, eqToHom₂_vcomp_left,
        hcomp_id_eqToHom₂, hcomp_eqToHom₂_id,
        eqToHom₂_vcomp_left, eqToHom₂_vcomp_left]

/-- Vertical composition `θ₂ • θ₁ : F ⇒ H` of pseudonatural transformations. -/
def vcomp {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (θ₂ : Strict2PsNat G H) (θ₁ : Strict2PsNat F G) : Strict2PsNat F H where
  app a := B.comp₁ (θ₂.app a) (θ₁.app a)
  natHom {a b} f :=
    B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (θ₂.app a) (θ₁.app a)))
      (B.vcomp (B.hcomp (θ₂.natHom f) (B.id₂ (θ₁.app a)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a)).symm)
          (B.vcomp (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom f))
            (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (θ₁.app b) (F.mapHom f))))))
  natInv {a b} f :=
    B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (θ₁.app b) (F.mapHom f)).symm)
      (B.vcomp (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natInv f))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a)))
          (B.vcomp (B.hcomp (θ₂.natInv f) (B.id₂ (θ₁.app a)))
            (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (θ₂.app a) (θ₁.app a)).symm))))
  nat_inv_hom {a b} f := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (θ₂.app a) (θ₁.app a)).symm),
        eqToHom₂_symm_left, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (θ₂.natInv f) _), B.interchange, θ₂.nat_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a))),
        eqToHom₂_symm_right, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (θ₂.app b)) _), B.interchange, B.id_vcomp, θ₁.nat_inv_hom, B.hcomp_id, B.id_vcomp,
        eqToHom₂_symm_left]
  nat_hom_inv {a b} f := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (θ₁.app b) (F.mapHom f))),
        eqToHom₂_symm_right, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (θ₂.app b)) _), B.interchange, B.id_vcomp, θ₁.nat_hom_inv, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a)).symm),
        eqToHom₂_symm_left, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (θ₂.natHom f) _), B.interchange, θ₂.nat_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        eqToHom₂_symm_right]
  nat_naturality {a b f g} α := by
    simp only [B.vcomp_assoc]
    rw [← B.hcomp_id (θ₂.app b) (θ₁.app b),
        B.hcomp_assoc (B.id₂ (θ₂.app b)) (B.id₂ (θ₁.app b)) (F.mapHom2 α)]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom g)),
        B.interchange, B.id_vcomp, θ₁.nat_naturality α,
        hcomp_id_vcomp B (θ₂.app b) (B.hcomp (G.mapHom2 α) (B.id₂ (θ₁.app a))) (θ₁.natHom f)]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom g) (θ₁.app a)).symm)]
    have ha1 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom g) (θ₁.app a)).symm)
      (B.vcomp z (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a)).symm)))
      (B.hcomp_assoc (B.id₂ (θ₂.app b)) (G.mapHom2 α) (B.id₂ (θ₁.app a)))
    simp only [B.vcomp_assoc] at ha1
    rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
        eqToHom₂_symm_right, B.vcomp_id] at ha1
    rw [ha1.symm]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (θ₂.natHom g) (B.id₂ (θ₁.app a))),
        B.interchange, B.id_vcomp, θ₂.nat_naturality α,
        hcomp_vcomp_id B (B.hcomp (H.mapHom2 α) (B.id₂ (θ₂.app a))) (θ₂.natHom f) (θ₁.app a)]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app a) (θ₁.app a))),
        B.hcomp_assoc (H.mapHom2 α) (B.id₂ (θ₂.app a)) (B.id₂ (θ₁.app a)),
        B.hcomp_id (θ₂.app a) (θ₁.app a), B.vcomp_assoc]
  nat_id a := by
    have h1 := θ₁.nat_id a
    have h2 := θ₂.nat_id a
    have h1' : θ₁.natHom (A.id₁ a) =
        B.eqToHom₂ (((congrArg (B.comp₁ (θ₁.app a)) (F.map_id₁ a)).trans (B.comp₁_id (θ₁.app a))).trans
          ((congrArg (fun x => B.comp₁ x (θ₁.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (θ₁.app a))).symm) := by
      have hc := congrArg (fun z => B.vcomp
        (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ₁.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (θ₁.app a))).symm)
        (B.vcomp z (B.eqToHom₂ ((congrArg (B.comp₁ (θ₁.app a)) (F.map_id₁ a)).trans (B.comp₁_id (θ₁.app a)))))) h1
      simp only [B.vcomp_assoc] at hc
      rw [eqToHom₂_symm_left, B.vcomp_id,
          ← B.vcomp_assoc (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          B.id_vcomp, eqToHom₂_vcomp_left] at hc
      exact hc
    have h2' : θ₂.natHom (A.id₁ a) =
        B.eqToHom₂ (((congrArg (B.comp₁ (θ₂.app a)) (G.map_id₁ a)).trans (B.comp₁_id (θ₂.app a))).trans
          ((congrArg (fun x => B.comp₁ x (θ₂.app a)) (H.map_id₁ a)).trans (B.id_comp₁ (θ₂.app a))).symm) := by
      have hc := congrArg (fun z => B.vcomp
        (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ₂.app a)) (H.map_id₁ a)).trans (B.id_comp₁ (θ₂.app a))).symm)
        (B.vcomp z (B.eqToHom₂ ((congrArg (B.comp₁ (θ₂.app a)) (G.map_id₁ a)).trans (B.comp₁_id (θ₂.app a)))))) h2
      simp only [B.vcomp_assoc] at hc
      rw [eqToHom₂_symm_left, B.vcomp_id,
          ← B.vcomp_assoc (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          B.id_vcomp, eqToHom₂_vcomp_left] at hc
      exact hc
    rw [h1', h2', hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
    simp only [eqToHom₂_vcomp_left]
    rfl
  nat_comp {a b c} g f := by
    have h1 := θ₁.nat_comp g f
    have h2 := θ₂.nat_comp g f
    -- Express `θ₁.natHom (comp₁ g f)` and `θ₂.natHom (comp₁ g f)` cleanly from `nat_comp`
    have h1' : B.vcomp (B.hcomp (B.id₂ (θ₂.app c)) (θ₁.natHom (A.comp₁ g f)))
        (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (θ₁.app c) (F.mapHom (A.comp₁ g f)))) =
      B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (θ₂.app c))
        ((congrArg (fun x => B.comp₁ x (θ₁.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (θ₁.app a)))).symm)
        (B.vcomp (B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (B.id₂ (G.mapHom g)) (θ₁.natHom f)))
          (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (θ₂.app c)) (B.assoc₁ (G.mapHom g) (θ₁.app b) (F.mapHom f))))
            (B.vcomp (B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (θ₁.natHom g) (B.id₂ (F.mapHom f))))
              (B.eqToHom₂ ((B.assoc₁ (θ₂.app c) (θ₁.app c) (F.mapHom (A.comp₁ g f))).trans
                (congrArg (B.comp₁ (θ₂.app c)) ((B.assoc₁ (θ₁.app c) (F.mapHom g) (F.mapHom f)).trans
                  (congrArg (B.comp₁ (θ₁.app c)) (F.map_comp₁ g f).symm)).symm)))))) := by
      have hc := congrArg (fun z => B.hcomp (B.id₂ (θ₂.app c)) z) h1
      simp only [hcomp_id_vcomp, hcomp_id_eqToHom₂] at hc
      have hc2 := congrArg (fun z => B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (θ₂.app c))
        ((congrArg (fun x => B.comp₁ x (θ₁.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (θ₁.app a)))).symm)
        (B.vcomp z (B.eqToHom₂ ((B.assoc₁ (θ₂.app c) (θ₁.app c) (F.mapHom (A.comp₁ g f))).trans
          (congrArg (B.comp₁ (θ₂.app c)) ((B.assoc₁ (θ₁.app c) (F.mapHom g) (F.mapHom f)).trans
            (congrArg (B.comp₁ (θ₁.app c)) (F.map_comp₁ g f).symm)).symm))))) hc
      simp only [B.vcomp_assoc] at hc2
      rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          eqToHom₂_vcomp_left] at hc2
      exact hc2
    have h2' : θ₂.natHom (A.comp₁ g f) =
      B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ₂.app a)) (H.map_comp₁ g f)).trans (B.assoc₁ (H.mapHom g) (H.mapHom f) (θ₂.app a))).symm)
        (B.vcomp (B.hcomp (B.id₂ (H.mapHom g)) (θ₂.natHom f))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (G.mapHom f)))
            (B.vcomp (B.hcomp (θ₂.natHom g) (B.id₂ (G.mapHom f)))
              (B.eqToHom₂ ((B.assoc₁ (θ₂.app c) (G.mapHom g) (G.mapHom f)).trans (congrArg (B.comp₁ (θ₂.app c)) (G.map_comp₁ g f).symm)).symm)))) := by
      have hc := congrArg (fun z => B.vcomp
        (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ₂.app a)) (H.map_comp₁ g f)).trans (B.assoc₁ (H.mapHom g) (H.mapHom f) (θ₂.app a))).symm)
        (B.vcomp z (B.eqToHom₂ ((B.assoc₁ (θ₂.app c) (G.mapHom g) (G.mapHom f)).trans (congrArg (B.comp₁ (θ₂.app c)) (G.map_comp₁ g f).symm)).symm))) h2
      simp only [B.vcomp_assoc] at hc
      rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          eqToHom₂_symm_right, B.vcomp_id] at hc
      exact hc
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (θ₂.app c)) (θ₁.natHom (A.comp₁ g f))), h1', h2']
    simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
    simp only [B.vcomp_assoc, eqToHom₂_vcomp_left, eqToHom₂_vcomp_assoc]
    -- Step A: reassociate first factor on LHS using `hcomp_assoc (id₂ (H g)) (θ₂.natHom f) (id₂ (θ₁ a))`
    have haA' : B.hcomp (B.hcomp (B.id₂ (H.mapHom g)) (θ₂.natHom f)) (B.id₂ (θ₁.app a)) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (B.comp₁ (H.mapHom f) (θ₂.app a)) (θ₁.app a)).symm)
          (B.vcomp (B.hcomp (B.id₂ (H.mapHom g)) (B.hcomp (θ₂.natHom f) (B.id₂ (θ₁.app a))))
            (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (B.comp₁ (θ₂.app b) (G.mapHom f)) (θ₁.app a)))) := by
      have haA := B.hcomp_assoc (B.id₂ (H.mapHom g)) (θ₂.natHom f) (B.id₂ (θ₁.app a))
      have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (B.comp₁ (H.mapHom f) (θ₂.app a)) (θ₁.app a)).symm) z) haA
      rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc
      exact hc
    rw [haA']
    simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc]
    -- Reassociate middle two factors on LHS and RHS to `(θ₂.natHom g) • (θ₁.natHom f)`
    have hL1 : B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (G.mapHom f) (θ₁.app a)))
        (B.hcomp (B.hcomp (θ₂.natHom g) (B.id₂ (G.mapHom f))) (B.id₂ (θ₁.app a))) =
      B.vcomp (B.hcomp (θ₂.natHom g) (B.id₂ (B.comp₁ (G.mapHom f) (θ₁.app a))))
        (B.eqToHom₂ (B.assoc₁ (B.comp₁ (θ₂.app c) (G.mapHom g)) (G.mapHom f) (θ₁.app a))) := by
      have h := B.hcomp_assoc (θ₂.natHom g) (B.id₂ (G.mapHom f)) (B.id₂ (θ₁.app a))
      rw [B.hcomp_id (G.mapHom f) (θ₁.app a)] at h
      exact h
    have hL2 : B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm)
        (B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (B.id₂ (G.mapHom g)) (θ₁.natHom f))) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ (θ₂.app c) (G.mapHom g))) (θ₁.natHom f))
        (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm) := by
      have h := B.hcomp_assoc (B.id₂ (θ₂.app c)) (B.id₂ (G.mapHom g)) (θ₁.natHom f)
      rw [B.hcomp_id (θ₂.app c) (G.mapHom g)] at h
      have h' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm)
        (B.vcomp z (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm))) h
      simp only [B.vcomp_assoc] at h'
      rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          eqToHom₂_symm_right, B.vcomp_id] at h'
      exact h'.symm
    have hR1 : B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm)
        (B.hcomp (B.id₂ (H.mapHom g)) (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom f))) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ (H.mapHom g) (θ₂.app b))) (θ₁.natHom f))
        (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm) := by
      have h := B.hcomp_assoc (B.id₂ (H.mapHom g)) (B.id₂ (θ₂.app b)) (θ₁.natHom f)
      rw [B.hcomp_id (H.mapHom g) (θ₂.app b)] at h
      have h' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm)
        (B.vcomp z (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm))) h
      simp only [B.vcomp_assoc] at h'
      rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
          eqToHom₂_symm_right, B.vcomp_id] at h'
      exact h'.symm
    have hR2 : B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (θ₁.app b) (F.mapHom f)))
        (B.hcomp (B.hcomp (θ₂.natHom g) (B.id₂ (θ₁.app b))) (B.id₂ (F.mapHom f))) =
      B.vcomp (B.hcomp (θ₂.natHom g) (B.id₂ (B.comp₁ (θ₁.app b) (F.mapHom f))))
        (B.eqToHom₂ (B.assoc₁ (B.comp₁ (θ₂.app c) (G.mapHom g)) (θ₁.app b) (F.mapHom f))) := by
      have h := B.hcomp_assoc (θ₂.natHom g) (B.id₂ (θ₁.app b)) (B.id₂ (F.mapHom f))
      rw [B.hcomp_id (θ₁.app b) (F.mapHom f)] at h
      exact h
    have hD : B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (B.comp₁ (G.mapHom g) (θ₁.app b)) (F.mapHom f)))
        (B.hcomp (B.hcomp (B.id₂ (θ₂.app c)) (θ₁.natHom g)) (B.id₂ (F.mapHom f))) =
      B.vcomp (B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (θ₁.natHom g) (B.id₂ (F.mapHom f))))
        (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (B.comp₁ (θ₁.app c) (F.mapHom g)) (F.mapHom f))) :=
      B.hcomp_assoc (B.id₂ (θ₂.app c)) (θ₁.natHom g) (B.id₂ (F.mapHom f))
    congr 1
    -- Direct clean proof of the middle swap & last factor:
    have hL1' : B.hcomp (B.hcomp (θ₂.natHom g) (B.id₂ (G.mapHom f))) (B.id₂ (θ₁.app a)) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (G.mapHom f) (θ₁.app a)).symm)
          (B.vcomp (B.hcomp (θ₂.natHom g) (B.id₂ (B.comp₁ (G.mapHom f) (θ₁.app a))))
            (B.eqToHom₂ (B.assoc₁ (B.comp₁ (θ₂.app c) (G.mapHom g)) (G.mapHom f) (θ₁.app a)))) := by
      have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (G.mapHom f) (θ₁.app a)).symm) z) hL1
      rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc
      exact hc
    have hL2' : B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (B.id₂ (G.mapHom g)) (θ₁.natHom f)) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (G.mapHom f) (θ₁.app a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (θ₂.app c) (G.mapHom g))) (θ₁.natHom f))
            (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm)) := by
      have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (G.mapHom g) (B.comp₁ (G.mapHom f) (θ₁.app a)))) z) hL2
      rw [← B.vcomp_assoc, eqToHom₂_symm_right, B.id_vcomp] at hc
      exact hc
    have hR1' : B.hcomp (B.id₂ (H.mapHom g)) (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom f)) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (H.mapHom g) (θ₂.app b))) (θ₁.natHom f))
            (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (θ₁.app b) (F.mapHom f))).symm)) := by
      have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom g) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a)))) z) hR1
      rw [← B.vcomp_assoc, eqToHom₂_symm_right, B.id_vcomp] at hc
      exact hc
    have hR2' : B.hcomp (B.hcomp (θ₂.natHom g) (B.id₂ (θ₁.app b))) (B.id₂ (F.mapHom f)) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (θ₁.app b) (F.mapHom f)).symm)
          (B.vcomp (B.hcomp (θ₂.natHom g) (B.id₂ (B.comp₁ (θ₁.app b) (F.mapHom f))))
            (B.eqToHom₂ (B.assoc₁ (B.comp₁ (θ₂.app c) (G.mapHom g)) (θ₁.app b) (F.mapHom f)))) := by
      have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (H.mapHom g) (θ₂.app b)) (θ₁.app b) (F.mapHom f)).symm) z) hR2
      rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc
      exact hc
    have hD' : B.hcomp (B.id₂ (θ₂.app c)) (B.hcomp (θ₁.natHom g) (B.id₂ (F.mapHom f))) =
        B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (B.comp₁ (G.mapHom g) (θ₁.app b)) (F.mapHom f)))
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ (θ₂.app c)) (θ₁.natHom g)) (B.id₂ (F.mapHom f)))
            (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (B.comp₁ (θ₁.app c) (F.mapHom g)) (F.mapHom f)).symm)) := by
      have hc := congrArg (fun z => B.vcomp z (B.eqToHom₂ (B.assoc₁ (θ₂.app c) (B.comp₁ (θ₁.app c) (F.mapHom g)) (F.mapHom f)).symm)) hD
      simp only [B.vcomp_assoc] at hc
      rw [eqToHom₂_symm_right, B.vcomp_id] at hc
      exact hc.symm
    rw [hL1', hL2', hR1', hR2', hD']
    simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc, Strict2CatCore.eqToHom₂_refl, B.id_vcomp]
    rw [eqToHom₂_vcomp_left]
    congr 1
    rw [← B.vcomp_assoc (B.hcomp (θ₂.natHom g) _), B.interchange, B.vcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (H.mapHom g) (θ₂.app b))) _), B.interchange, B.id_vcomp, B.vcomp_id]

theorem id_vcomp {A B : Strict2Cat} {F G : Strict2Functor A B} (θ : Strict2PsNat F G) :
    vcomp (id G) θ = θ := by
  refine ext (fun a => B.id_comp₁ (θ.app a)) ?_
  intro a b f
  change B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (G.mapHom f)) (B.id_comp₁ (θ.app a))))
      (B.vcomp ((vcomp (id G) θ).natHom f)
        (B.eqToHom₂ (congrArg (fun x => B.comp₁ x (F.mapHom f)) (B.id_comp₁ (θ.app b)).symm))) =
    θ.natHom f
  dsimp only [vcomp, id]
  rw [hcomp_eqToHom₂_id]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc]
  have hid : B.hcomp (B.id₂ (B.id₁ (G.mapObj b))) (θ.natHom f) =
      B.vcomp (B.eqToHom₂ (B.id_comp₁ (B.comp₁ (G.mapHom f) (θ.app a))).symm)
        (B.vcomp (θ.natHom f) (B.eqToHom₂ (B.id_comp₁ (B.comp₁ (θ.app b) (F.mapHom f))))) := by
    have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.id_comp₁ (B.comp₁ (G.mapHom f) (θ.app a))).symm) z) (B.id_hcomp (θ.natHom f))
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc
    exact hc
  rw [hid]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc, Strict2CatCore.eqToHom₂_refl, B.id_vcomp]
  erw [eqToHom₂_vcomp_left]
  exact B.vcomp_id (θ.natHom f)

theorem vcomp_id {A B : Strict2Cat} {F G : Strict2Functor A B} (θ : Strict2PsNat F G) :
    vcomp θ (id F) = θ := by
  refine ext (fun a => B.comp₁_id (θ.app a)) ?_
  intro a b f
  change B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (G.mapHom f)) (B.comp₁_id (θ.app a))))
      (B.vcomp ((vcomp θ (id F)).natHom f)
        (B.eqToHom₂ (congrArg (fun x => B.comp₁ x (F.mapHom f)) (B.comp₁_id (θ.app b)).symm))) =
    θ.natHom f
  dsimp only [vcomp, id]
  rw [hcomp_id_eqToHom₂]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc]
  have hid : B.hcomp (θ.natHom f) (B.id₂ (B.id₁ (F.mapObj a))) =
      B.vcomp (B.eqToHom₂ (B.comp₁_id (B.comp₁ (G.mapHom f) (θ.app a))).symm)
        (B.vcomp (θ.natHom f) (B.eqToHom₂ (B.comp₁_id (B.comp₁ (θ.app b) (F.mapHom f))))) := by
    have hc := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id (B.comp₁ (G.mapHom f) (θ.app a))).symm) z) (B.hcomp_id_right (θ.natHom f))
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc
    exact hc
  rw [hid]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc, Strict2CatCore.eqToHom₂_refl, B.id_vcomp]
  erw [eqToHom₂_vcomp_left]
  exact B.vcomp_id (θ.natHom f)

theorem vcomp_assoc {A B : Strict2Cat} {F G H K : Strict2Functor A B}
    (θ₃ : Strict2PsNat H K) (θ₂ : Strict2PsNat G H) (θ₁ : Strict2PsNat F G) :
    vcomp (vcomp θ₃ θ₂) θ₁ = vcomp θ₃ (vcomp θ₂ θ₁) := by
  refine ext (fun a => B.assoc₁ (θ₃.app a) (θ₂.app a) (θ₁.app a)) ?_
  intro a b f
  change B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ (K.mapHom f)) (B.assoc₁ (θ₃.app a) (θ₂.app a) (θ₁.app a))))
      (B.vcomp ((vcomp (vcomp θ₃ θ₂) θ₁).natHom f)
        (B.eqToHom₂ (congrArg (fun x => B.comp₁ x (F.mapHom f)) (B.assoc₁ (θ₃.app b) (θ₂.app b) (θ₁.app b)).symm))) =
    (vcomp θ₃ (vcomp θ₂ θ₁)).natHom f
  dsimp only [vcomp]
  simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_left]
  have h1 : B.hcomp (B.hcomp (θ₃.natHom f) (B.id₂ (θ₂.app a))) (B.id₂ (θ₁.app a)) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (K.mapHom f) (θ₃.app a)) (θ₂.app a) (θ₁.app a)).symm)
        (B.vcomp (B.hcomp (θ₃.natHom f) (B.id₂ (B.comp₁ (θ₂.app a) (θ₁.app a))))
          (B.eqToHom₂ (B.assoc₁ (B.comp₁ (θ₃.app b) (H.mapHom f)) (θ₂.app a) (θ₁.app a)))) := by
    have hc := B.hcomp_assoc (θ₃.natHom f) (B.id₂ (θ₂.app a)) (B.id₂ (θ₁.app a))
    rw [B.hcomp_id (θ₂.app a) (θ₁.app a)] at hc
    have hc' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ (K.mapHom f) (θ₃.app a)) (θ₂.app a) (θ₁.app a)).symm) z) hc
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc'
    exact hc'
  have h2 : B.hcomp (B.hcomp (B.id₂ (θ₃.app b)) (θ₂.natHom f)) (B.id₂ (θ₁.app a)) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (B.comp₁ (H.mapHom f) (θ₂.app a)) (θ₁.app a)).symm)
        (B.vcomp (B.hcomp (B.id₂ (θ₃.app b)) (B.hcomp (θ₂.natHom f) (B.id₂ (θ₁.app a))))
          (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (B.comp₁ (θ₂.app b) (G.mapHom f)) (θ₁.app a)))) := by
    have hc := B.hcomp_assoc (B.id₂ (θ₃.app b)) (θ₂.natHom f) (B.id₂ (θ₁.app a))
    have hc' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (B.comp₁ (H.mapHom f) (θ₂.app a)) (θ₁.app a)).symm) z) hc
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc'
    exact hc'
  have h3 : B.hcomp (B.id₂ (B.comp₁ (θ₃.app b) (θ₂.app b))) (θ₁.natHom f) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm)
        (B.vcomp (B.hcomp (B.id₂ (θ₃.app b)) (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom f)))
          (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (θ₂.app b) (B.comp₁ (θ₁.app b) (F.mapHom f))))) := by
    have hc := B.hcomp_assoc (B.id₂ (θ₃.app b)) (B.id₂ (θ₂.app b)) (θ₁.natHom f)
    rw [B.hcomp_id (θ₃.app b) (θ₂.app b)] at hc
    have hc' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (θ₃.app b) (θ₂.app b) (B.comp₁ (G.mapHom f) (θ₁.app a))).symm) z) hc
    rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at hc'
    exact hc'
  rw [h1, h2, h3]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_assoc]
  erw [eqToHom₂_vcomp_left]

end Strict2PsNat

/-! ## 3. Modifications Between Pseudonatural Transformations -/

/-- A **modification** `m : θ ⇛ η` between pseudonatural transformations `θ, η : F ⇒ G`. -/
structure Strict2Mod {A B : Strict2Cat} {F G : Strict2Functor A B}
    (θ η : Strict2PsNat F G) where
  app : ∀ (a : A.Obj), B.Hom2 (θ.app a) (η.app a)
  naturality : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.vcomp (η.natHom f) (B.hcomp (app b) (B.id₂ (F.mapHom f))) =
      B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (app a)) (θ.natHom f)

namespace Strict2Mod

theorem ext {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} {m₁ m₂ : Strict2Mod θ η}
    (h : ∀ a, m₁.app a = m₂.app a) : m₁ = m₂ := by
  have h' : m₁.app = m₂.app := funext h
  cases m₁; cases m₂; cases h'; rfl

def id {A B : Strict2Cat} {F G : Strict2Functor A B} (θ : Strict2PsNat F G) :
    Strict2Mod θ θ where
  app a := B.id₂ (θ.app a)
  naturality f := by
    rw [B.hcomp_id, B.hcomp_id, B.vcomp_id, B.id_vcomp]

def vcomp {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ θ₃ : Strict2PsNat F G}
    (m₂ : Strict2Mod θ₂ θ₃) (m₁ : Strict2Mod θ₁ θ₂) : Strict2Mod θ₁ θ₃ where
  app a := B.vcomp (m₂.app a) (m₁.app a)
  naturality {a b} f := by
    have hF : B.hcomp (B.vcomp (m₂.app b) (m₁.app b)) (B.id₂ (F.mapHom f)) =
        B.vcomp (B.hcomp (m₂.app b) (B.id₂ (F.mapHom f))) (B.hcomp (m₁.app b) (B.id₂ (F.mapHom f))) := by
      rw [B.interchange, B.id_vcomp]
    have hG : B.hcomp (B.id₂ (G.mapHom f)) (B.vcomp (m₂.app a) (m₁.app a)) =
        B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (m₂.app a)) (B.hcomp (B.id₂ (G.mapHom f)) (m₁.app a)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hF, hG, ← B.vcomp_assoc, m₂.naturality f, B.vcomp_assoc, m₁.naturality f, ← B.vcomp_assoc]

def hcomp {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {θ₂ η₂ : Strict2PsNat G H} {θ₁ η₁ : Strict2PsNat F G}
    (m₂ : Strict2Mod θ₂ η₂) (m₁ : Strict2Mod θ₁ η₁) :
    Strict2Mod (Strict2PsNat.vcomp θ₂ θ₁) (Strict2PsNat.vcomp η₂ η₁) where
  app a := B.hcomp (m₂.app a) (m₁.app a)
  naturality {a b} f := by
    dsimp only [Strict2PsNat.vcomp]
    simp only [B.vcomp_assoc]
    rw [B.hcomp_assoc (m₂.app b) (m₁.app b) (B.id₂ (F.mapHom f))]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (η₂.app b)) (η₁.natHom f)),
        B.interchange, B.id_vcomp, m₁.naturality f]
    have hsw1 : B.hcomp (m₂.app b) (B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (m₁.app a)) (θ₁.natHom f)) =
        B.vcomp (B.hcomp (m₂.app b) (B.hcomp (B.id₂ (G.mapHom f)) (m₁.app a)))
          (B.hcomp (B.id₂ (θ₂.app b)) (θ₁.natHom f)) := by
      rw [B.interchange, B.vcomp_id]
    rw [hsw1]
    simp only [B.vcomp_assoc]
    have ha1 := B.hcomp_assoc (m₂.app b) (B.id₂ (G.mapHom f)) (m₁.app a)
    have ha1' := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.assoc₁ (η₂.app b) (G.mapHom f) (η₁.app a)).symm)
      (B.vcomp z (B.eqToHom₂ (B.assoc₁ (θ₂.app b) (G.mapHom f) (θ₁.app a)).symm))) ha1
    simp only [B.vcomp_assoc] at ha1'
    rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), eqToHom₂_symm_left, B.id_vcomp,
        eqToHom₂_symm_right, B.vcomp_id] at ha1'
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (η₂.app b) (G.mapHom f) (η₁.app a)).symm),
        ← ha1']
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (η₂.natHom f) (B.id₂ (η₁.app a))),
        B.interchange, B.id_vcomp, m₂.naturality f]
    have hsw2 : B.hcomp (B.vcomp (B.hcomp (B.id₂ (H.mapHom f)) (m₂.app a)) (θ₂.natHom f)) (m₁.app a) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ (H.mapHom f)) (m₂.app a)) (m₁.app a))
          (B.hcomp (θ₂.natHom f) (B.id₂ (θ₁.app a))) := by
      rw [B.interchange, B.vcomp_id]
    rw [hsw2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (η₂.app a) (η₁.app a))),
        B.hcomp_assoc (B.id₂ (H.mapHom f)) (m₂.app a) (m₁.app a), B.vcomp_assoc]

end Strict2Mod

/-! ## 4. The Strict 2-Category `PsNat2Cat A B` -/

private abbrev PsNat2CatCore (A B : Strict2Cat) : Strict2CatCore where
  Obj := Strict2Functor A B
  Hom F G := Strict2PsNat F G
  Hom2 θ η := Strict2Mod θ η
  id₁ F := Strict2PsNat.id F
  comp₁ θ₂ θ₁ := Strict2PsNat.vcomp θ₂ θ₁
  id₂ θ := Strict2Mod.id θ
  vcomp m₂ m₁ := Strict2Mod.vcomp m₂ m₁
  hcomp m₂ m₁ := Strict2Mod.hcomp m₂ m₁
  vcomp_assoc m₃ m₂ m₁ := Strict2Mod.ext fun a => B.vcomp_assoc (m₃.app a) (m₂.app a) (m₁.app a)
  id_vcomp m := Strict2Mod.ext fun a => B.id_vcomp (m.app a)
  vcomp_id m := Strict2Mod.ext fun a => B.vcomp_id (m.app a)
  interchange m₂ m₁ n₂ n₁ := Strict2Mod.ext fun a => B.interchange (m₂.app a) (m₁.app a) (n₂.app a) (n₁.app a)
  hcomp_id θ₂ θ₁ := Strict2Mod.ext fun a => B.hcomp_id (θ₂.app a) (θ₁.app a)
  id_comp₁ θ := Strict2PsNat.id_vcomp θ
  comp₁_id θ := Strict2PsNat.vcomp_id θ
  assoc₁ θ₃ θ₂ θ₁ := Strict2PsNat.vcomp_assoc θ₃ θ₂ θ₁

private theorem PsNat2CatCore_eqToHom₂_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (p : θ = η) (a : A.Obj) :
    ((PsNat2CatCore A B).eqToHom₂ p).app a = B.eqToHom₂ (congrArg (fun t => t.app a) p) := by
  cases p; rfl

/-- The strict 2-category `PsNat2Cat A B` of strict 2-functors `A → B`,
pseudonatural transformations, and modifications. -/
abbrev PsNat2Cat (A B : Strict2Cat) : Strict2Cat where
  toStrict2CatCore := PsNat2CatCore A B
  id_hcomp {F G θ η} m := Strict2Mod.ext fun a => by
    change B.vcomp (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.id_vcomp η)).app a)
        (B.hcomp (B.id₂ (B.id₁ (G.mapObj a))) (m.app a)) =
      B.vcomp (m.app a) (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.id_vcomp θ)).app a)
    rw [PsNat2CatCore_eqToHom₂_app, PsNat2CatCore_eqToHom₂_app]
    exact B.id_hcomp (m.app a)
  hcomp_id_right {F G θ η} m := Strict2Mod.ext fun a => by
    change B.vcomp (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.vcomp_id η)).app a)
        (B.hcomp (m.app a) (B.id₂ (B.id₁ (F.mapObj a)))) =
      B.vcomp (m.app a) (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.vcomp_id θ)).app a)
    rw [PsNat2CatCore_eqToHom₂_app, PsNat2CatCore_eqToHom₂_app]
    exact B.hcomp_id_right (m.app a)
  hcomp_assoc {F G H K θ₃ η₃ θ₂ η₂ θ₁ η₁} m₃ m₂ m₁ := Strict2Mod.ext fun a => by
    change B.vcomp (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.vcomp_assoc η₃ η₂ η₁)).app a)
        (B.hcomp (B.hcomp (m₃.app a) (m₂.app a)) (m₁.app a)) =
      B.vcomp (B.hcomp (m₃.app a) (B.hcomp (m₂.app a) (m₁.app a)))
        (((PsNat2CatCore A B).eqToHom₂ (Strict2PsNat.vcomp_assoc θ₃ θ₂ θ₁)).app a)
    rw [PsNat2CatCore_eqToHom₂_app, PsNat2CatCore_eqToHom₂_app]
    exact B.hcomp_assoc (m₃.app a) (m₂.app a) (m₁.app a)

theorem PsNat2Cat_eqToHom₂_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (p : θ = η) (a : A.Obj) :
    ((PsNat2Cat A B).eqToHom₂ p).app a = B.eqToHom₂ (congrArg (fun t => t.app a) p) := by
  cases p; rfl

private theorem PsNat2Cat_vcomp_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ θ₃ : Strict2PsNat F G} (m₂ : Strict2Mod θ₂ θ₃) (m₁ : Strict2Mod θ₁ θ₂) (a : A.Obj) :
    ((PsNat2Cat A B).vcomp m₂ m₁).app a = B.vcomp (m₂.app a) (m₁.app a) := rfl

private theorem PsNat2Cat_hcomp_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {θ₂ η₂ : Strict2PsNat G H} {θ₁ η₁ : Strict2PsNat F G}
    (m₂ : Strict2Mod θ₂ η₂) (m₁ : Strict2Mod θ₁ η₁) (a : A.Obj) :
    ((PsNat2Cat A B).hcomp m₂ m₁).app a = B.hcomp (m₂.app a) (m₁.app a) := rfl

private theorem PsNat2Cat_whiskerL_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) {θ₁ θ₂ : Strict2PsNat F G} (m : Strict2Mod θ₁ θ₂) (a : A.Obj) :
    ((PsNat2Cat A B).whiskerL η m).app a = B.hcomp (B.id₂ (η.app a)) (m.app a) := rfl

private theorem PsNat2Cat_whiskerR_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {η₁ η₂ : Strict2PsNat G H} (m : Strict2Mod η₁ η₂) (θ : Strict2PsNat F G) (a : A.Obj) :
    ((PsNat2Cat A B).whiskerR m θ).app a = B.hcomp (m.app a) (B.id₂ (θ.app a)) := rfl

/-! ## 5. Whiskering on `Strict2PsNat` and `Strict2Mod` -/

namespace Strict2PsNat

/-- Left whiskering of a pseudonatural transformation `α : F₁ ⇒ F₂` by a strict 2-functor `G : B → C`. -/
def whiskerL {A B C : Strict2Cat} (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    Strict2PsNat (G.comp F₁) (G.comp F₂) where
  app a := G.mapHom (α.app a)
  natHom {a b} f :=
    C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)))
      (C.vcomp (G.mapHom2 (α.natHom f))
        (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom f)).symm))
  natInv {a b} f :=
    C.vcomp (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom f)))
      (C.vcomp (G.mapHom2 (α.natInv f))
        (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)).symm))
  nat_inv_hom {a b} f := by
    dsimp only [Strict2Functor.comp]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (G.mapHom2 (α.natInv f)), ← G.map_vcomp, α.nat_inv_hom, G.map_id₂,
        C.id_vcomp, eqToHom₂_symm_right]
  nat_hom_inv {a b} f := by
    dsimp only [Strict2Functor.comp]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom f)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (G.mapHom2 (α.natHom f)), ← G.map_vcomp, α.nat_hom_inv, G.map_id₂,
        C.id_vcomp, eqToHom₂_symm_right]
  nat_naturality {a b f g} ϕ := by
    have hL : C.hcomp (C.id₂ (G.mapHom (α.app b))) (G.mapHom2 (F₁.mapHom2 ϕ)) =
        C.vcomp (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom g)))
          (C.vcomp (G.mapHom2 (B.hcomp (B.id₂ (α.app b)) (F₁.mapHom2 ϕ)))
            (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom f)).symm)) := by
      have hm := G.map_hcomp (B.id₂ (α.app b)) (F₁.mapHom2 ϕ)
      rw [G.map_id₂] at hm
      have hc := congrArg (fun z => C.vcomp (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom g)))
        (C.vcomp z (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom f)).symm))) hm
      simp only [C.vcomp_assoc] at hc
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_right, C.id_vcomp,
          eqToHom₂_symm_right, C.vcomp_id] at hc
      exact hc.symm
    have hR : C.hcomp (G.mapHom2 (F₂.mapHom2 ϕ)) (C.id₂ (G.mapHom (α.app a))) =
        C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom g) (α.app a)))
          (C.vcomp (G.mapHom2 (B.hcomp (F₂.mapHom2 ϕ) (B.id₂ (α.app a))))
            (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)).symm)) := by
      have hm := G.map_hcomp (F₂.mapHom2 ϕ) (B.id₂ (α.app a))
      rw [G.map_id₂] at hm
      have hc := congrArg (fun z => C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom g) (α.app a)))
        (C.vcomp z (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)).symm))) hm
      simp only [C.vcomp_assoc] at hc
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_right, C.id_vcomp,
          eqToHom₂_symm_right, C.vcomp_id] at hc
      exact hc.symm
    change C.vcomp (C.vcomp (C.eqToHom₂ _) (C.vcomp (G.mapHom2 (α.natHom g)) (C.eqToHom₂ _)))
        (C.hcomp (C.id₂ (G.mapHom (α.app b))) (G.mapHom2 (F₁.mapHom2 ϕ))) =
      C.vcomp (C.hcomp (G.mapHom2 (F₂.mapHom2 ϕ)) (C.id₂ (G.mapHom (α.app a))))
        (C.vcomp (C.eqToHom₂ _) (C.vcomp (G.mapHom2 (α.natHom f)) (C.eqToHom₂ _)))
    rw [hL, hR]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (α.app b) (F₁.mapHom g)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α.app a)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (G.mapHom2 (α.natHom g)), ← G.map_vcomp, α.nat_naturality ϕ, G.map_vcomp,
        C.vcomp_assoc]
  nat_id a := by
    dsimp only [Strict2Functor.comp]
    have h := congrArg G.mapHom2 (α.nat_id a)
    rw [G.map_vcomp, G.map_vcomp, G.map_eqToHom₂, G.map_eqToHom₂, G.map_id₂] at h
    simp only [C.vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_left]
    exact h
  nat_comp {a b c} g f := by
    dsimp only [Strict2Functor.comp]
    have h := congrArg G.mapHom2 (α.nat_comp g f)
    rw [G.map_vcomp, G.map_vcomp, G.map_vcomp, G.map_vcomp,
        G.map_eqToHom₂, G.map_eqToHom₂, G.map_eqToHom₂,
        G.map_hcomp, G.map_hcomp, G.map_id₂, G.map_id₂] at h
    have h' : G.mapHom2 (α.natHom (A.comp₁ g f)) =
        C.vcomp (C.eqToHom₂ (congrArg G.mapHom ((congrArg (fun x => B.comp₁ x (α.app a)) (F₂.map_comp₁ g f)).trans (B.assoc₁ (F₂.mapHom g) (F₂.mapHom f) (α.app a)))).symm)
          (C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom g) (B.comp₁ (F₂.mapHom f) (α.app a))).symm)
            (C.vcomp (C.hcomp (C.id₂ (G.mapHom (F₂.mapHom g))) (G.mapHom2 (α.natHom f)))
              (C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom g) (B.comp₁ (α.app b) (F₁.mapHom f))))
                (C.vcomp (C.eqToHom₂ (congrArg G.mapHom (B.assoc₁ (F₂.mapHom g) (α.app b) (F₁.mapHom f))))
                  (C.vcomp (C.eqToHom₂ (G.map_comp₁ (B.comp₁ (F₂.mapHom g) (α.app b)) (F₁.mapHom f)).symm)
                    (C.vcomp (C.hcomp (G.mapHom2 (α.natHom g)) (C.id₂ (G.mapHom (F₁.mapHom f))))
                      (C.vcomp (C.eqToHom₂ (G.map_comp₁ (B.comp₁ (α.app c) (F₁.mapHom g)) (F₁.mapHom f)))
                        (C.eqToHom₂ (congrArg G.mapHom ((B.assoc₁ (α.app c) (F₁.mapHom g) (F₁.mapHom f)).trans (congrArg (B.comp₁ (α.app c)) (F₁.map_comp₁ g f).symm))).symm)))))))) := by
      have hc := congrArg (fun z => C.vcomp
        (C.eqToHom₂ (congrArg G.mapHom ((congrArg (fun x => B.comp₁ x (α.app a)) (F₂.map_comp₁ g f)).trans (B.assoc₁ (F₂.mapHom g) (F₂.mapHom f) (α.app a)))).symm)
        (C.vcomp z (C.eqToHom₂ (congrArg G.mapHom ((B.assoc₁ (α.app c) (F₁.mapHom g) (F₁.mapHom f)).trans (congrArg (B.comp₁ (α.app c)) (F₁.map_comp₁ g f).symm))).symm))) h
      simp only [C.vcomp_assoc] at hc
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_left, C.id_vcomp,
          eqToHom₂_symm_right, C.vcomp_id] at hc
      exact hc
    rw [h']
    simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
    simp only [C.vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_left]

/-- Right whiskering of a pseudonatural transformation `β : G₁ ⇒ G₂` by a strict 2-functor `F : A → B`. -/
def whiskerR {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    (β : Strict2PsNat G₁ G₂) (F : Strict2Functor A B) :
    Strict2PsNat (G₁.comp F) (G₂.comp F) where
  app a := β.app (F.mapObj a)
  natHom f := β.natHom (F.mapHom f)
  natInv f := β.natInv (F.mapHom f)
  nat_inv_hom f := β.nat_inv_hom (F.mapHom f)
  nat_hom_inv f := β.nat_hom_inv (F.mapHom f)
  nat_naturality α := β.nat_naturality (F.mapHom2 α)
  nat_id a := by
    have hnat := β.nat_naturality (B.eqToHom₂ (F.map_id₁ a))
    rw [G₁.map_eqToHom₂, G₂.map_eqToHom₂, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id] at hnat
    have hnat' : β.natHom (F.mapHom (A.id₁ a)) =
        C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (β.app (F.mapObj a))) (congrArg G₂.mapHom (F.map_id₁ a))).symm)
          (C.vcomp (β.natHom (B.id₁ (F.mapObj a)))
            (C.eqToHom₂ (congrArg (C.comp₁ (β.app (F.mapObj a))) (congrArg G₁.mapHom (F.map_id₁ a))))) := by
      have hc := congrArg (fun z => C.vcomp
        (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (β.app (F.mapObj a))) (congrArg G₂.mapHom (F.map_id₁ a))).symm) z) hnat
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_left, C.id_vcomp] at hc
      exact hc.symm
    dsimp only [Strict2Functor.comp]
    rw [hnat']
    simp only [C.vcomp_assoc]
    erw [eqToHom₂_vcomp_assoc, eqToHom₂_vcomp_left]
    exact β.nat_id (F.mapObj a)
  nat_comp {a b c} g f := by
    have hnat := β.nat_naturality (B.eqToHom₂ (F.map_comp₁ g f))
    rw [G₁.map_eqToHom₂, G₂.map_eqToHom₂, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id] at hnat
    have hnat' : β.natHom (F.mapHom (A.comp₁ g f)) =
        C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (β.app (F.mapObj a))) (congrArg G₂.mapHom (F.map_comp₁ g f))).symm)
          (C.vcomp (β.natHom (B.comp₁ (F.mapHom g) (F.mapHom f)))
            (C.eqToHom₂ (congrArg (C.comp₁ (β.app (F.mapObj c))) (congrArg G₁.mapHom (F.map_comp₁ g f))))) := by
      have hc := congrArg (fun z => C.vcomp
        (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (β.app (F.mapObj a))) (congrArg G₂.mapHom (F.map_comp₁ g f))).symm) z) hnat
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_left, C.id_vcomp] at hc
      exact hc.symm
    dsimp only [Strict2Functor.comp]
    rw [hnat']
    simp only [C.vcomp_assoc]
    erw [eqToHom₂_vcomp_assoc, eqToHom₂_vcomp_left]
    exact β.nat_comp (F.mapHom g) (F.mapHom f)

theorem whiskerL_id {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) :
    whiskerL G (id F) = id (G.comp F) := by
  refine ext (fun a => G.map_id₁ (F.mapObj a)) ?_
  intro a b f
  dsimp only [whiskerL, id, Strict2Functor.comp]
  rw [G.map_eqToHom₂]
  simp only [C.vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_left]

theorem whiskerL_vcomp {A B C : Strict2Cat} (G : Strict2Functor B C)
    {F₁ F₂ F₃ : Strict2Functor A B} (α₂ : Strict2PsNat F₂ F₃) (α₁ : Strict2PsNat F₁ F₂) :
    whiskerL G (vcomp α₂ α₁) = vcomp (whiskerL G α₂) (whiskerL G α₁) := by
  refine ext (fun a => G.map_comp₁ (α₂.app a) (α₁.app a)) ?_
  intro a b f
  dsimp only [whiskerL, vcomp, Strict2Functor.comp]
  rw [G.map_vcomp, G.map_vcomp, G.map_vcomp, G.map_vcomp,
      G.map_eqToHom₂, G.map_eqToHom₂, G.map_eqToHom₂,
      G.map_hcomp, G.map_hcomp, G.map_id₂, G.map_id₂]
  simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
  simp only [C.vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_left]

theorem whiskerR_id {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) :
    whiskerR (id G) F = id (G.comp F) := rfl

theorem whiskerR_vcomp {A B C : Strict2Cat} {G₁ G₂ G₃ : Strict2Functor B C}
    (β₂ : Strict2PsNat G₂ G₃) (β₁ : Strict2PsNat G₁ G₂) (F : Strict2Functor A B) :
    whiskerR (vcomp β₂ β₁) F = vcomp (whiskerR β₂ F) (whiskerR β₁ F) := rfl

end Strict2PsNat

namespace Strict2Mod

/-- Left whiskering of a modification `m : α₁ ⇛ α₂` by a strict 2-functor `G : B → C`. -/
def whiskerL {A B C : Strict2Cat} (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} {α₁ α₂ : Strict2PsNat F₁ F₂}
    (m : Strict2Mod α₁ α₂) : Strict2Mod (α₁.whiskerL G) (α₂.whiskerL G) where
  app a := G.mapHom2 (m.app a)
  naturality {a b} f := by
    have hL : C.hcomp (G.mapHom2 (m.app b)) (C.id₂ (G.mapHom (F₁.mapHom f))) =
        C.vcomp (C.eqToHom₂ (G.map_comp₁ (α₂.app b) (F₁.mapHom f)))
          (C.vcomp (G.mapHom2 (B.hcomp (m.app b) (B.id₂ (F₁.mapHom f))))
            (C.eqToHom₂ (G.map_comp₁ (α₁.app b) (F₁.mapHom f)).symm)) := by
      have hm := G.map_hcomp (m.app b) (B.id₂ (F₁.mapHom f))
      rw [G.map_id₂] at hm
      have hc := congrArg (fun z => C.vcomp (C.eqToHom₂ (G.map_comp₁ (α₂.app b) (F₁.mapHom f)))
        (C.vcomp z (C.eqToHom₂ (G.map_comp₁ (α₁.app b) (F₁.mapHom f)).symm))) hm
      simp only [C.vcomp_assoc] at hc
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_right, C.id_vcomp,
          eqToHom₂_symm_right, C.vcomp_id] at hc
      exact hc.symm
    have hR : C.hcomp (C.id₂ (G.mapHom (F₂.mapHom f))) (G.mapHom2 (m.app a)) =
        C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α₂.app a)))
          (C.vcomp (G.mapHom2 (B.hcomp (B.id₂ (F₂.mapHom f)) (m.app a)))
            (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α₁.app a)).symm)) := by
      have hm := G.map_hcomp (B.id₂ (F₂.mapHom f)) (m.app a)
      rw [G.map_id₂] at hm
      have hc := congrArg (fun z => C.vcomp (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α₂.app a)))
        (C.vcomp z (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α₁.app a)).symm))) hm
      simp only [C.vcomp_assoc] at hc
      rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_right, C.id_vcomp,
          eqToHom₂_symm_right, C.vcomp_id] at hc
      exact hc.symm
    dsimp only [Strict2PsNat.whiskerL, Strict2Functor.comp]
    rw [hL, hR]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (α₂.app b) (F₁.mapHom f)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (C.eqToHom₂ (G.map_comp₁ (F₂.mapHom f) (α₁.app a)).symm),
        eqToHom₂_symm_left, C.id_vcomp,
        ← C.vcomp_assoc (G.mapHom2 (α₂.natHom f)), ← G.map_vcomp, m.naturality f, G.map_vcomp,
        C.vcomp_assoc]

/-- Right whiskering of a modification `n : β₁ ⇛ β₂` by a strict 2-functor `F : A → B`. -/
def whiskerR {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    {β₁ β₂ : Strict2PsNat G₁ G₂} (n : Strict2Mod β₁ β₂) (F : Strict2Functor A B) :
    Strict2Mod (β₁.whiskerR F) (β₂.whiskerR F) where
  app a := n.app (F.mapObj a)
  naturality f := n.naturality (F.mapHom f)

end Strict2Mod

/-! ## 6. Canonical Gray Interchanger & `indexedGray` (`G1`–`G9`) -/

private theorem whiskerL_id_functor {A B : Strict2Cat} {F₁ F₂ : Strict2Functor A B}
    (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (Strict2Functor.id B) = α := by
  refine Strict2PsNat.ext (fun _ => rfl) ?_
  intro a b f
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.id, Strict2Functor.comp]
  simp only [Strict2CatCore.eqToHom₂_refl, B.id_vcomp, B.vcomp_id]

private theorem whiskerL_comp_functor {A B C D : Strict2Cat}
    (H : Strict2Functor C D) (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (H.comp G) = (α.whiskerL G).whiskerL H := by
  refine Strict2PsNat.ext (fun _ => rfl) ?_
  intro a b f
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.comp]
  rw [H.map_vcomp, H.map_vcomp, H.map_eqToHom₂, H.map_eqToHom₂]
  simp only [Strict2CatCore.eqToHom₂_refl, D.id_vcomp, D.vcomp_id, D.vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_left]

private theorem id_hcomp_conj (B : Strict2Cat) {a b : B.Obj} {f g : B.Hom a b}
    (α : B.Hom2 f g) :
    B.vcomp (B.eqToHom₂ ((B.id_comp₁ g).trans (B.comp₁_id g).symm))
      (B.hcomp (B.id₂ (B.id₁ b)) α) =
    B.vcomp (B.hcomp α (B.id₂ (B.id₁ a)))
      (B.eqToHom₂ ((B.id_comp₁ f).trans (B.comp₁_id f).symm)) := by
  have h1 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) z) (B.id_hcomp α)
  rw [← B.vcomp_assoc, eqToHom₂_vcomp_left] at h1
  have h2 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) z) (B.hcomp_id_right α)
  rw [← B.vcomp_assoc, eqToHom₂_symm_left, B.id_vcomp] at h2
  rw [h1, h2]
  simp only [B.vcomp_assoc, eqToHom₂_vcomp_left]

/-- Underlying `GrayCore` of `indexedGray K` for any `I`-indexed family `K : I → Strict2Cat`. -/
private theorem indexedGray_whiskerL₃_hcomp {A B C : Strict2Cat} (G : Strict2Functor B C)
    {F₁ F₂ F₃ : Strict2Functor A B}
    {α₂ β₂ : Strict2PsNat F₂ F₃} {α₁ β₁ : Strict2PsNat F₁ F₂}
    (m₂ : Strict2Mod α₂ β₂) (m₁ : Strict2Mod α₁ β₁) :
    (PsNat2Cat A C).vcomp
      ((PsNat2Cat A C).eqToHom₂ (Strict2PsNat.whiskerL_vcomp G β₂ β₁))
      (Strict2Mod.whiskerL G ((PsNat2Cat A B).hcomp m₂ m₁)) =
    (PsNat2Cat A C).vcomp
      ((PsNat2Cat A C).hcomp (Strict2Mod.whiskerL G m₂) (Strict2Mod.whiskerL G m₁))
      ((PsNat2Cat A C).eqToHom₂ (Strict2PsNat.whiskerL_vcomp G α₂ α₁)) := by
  refine Strict2Mod.ext fun a => ?_
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.whiskerL]
  rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
  change C.vcomp (C.eqToHom₂ (G.map_comp₁ (β₂.app a) (β₁.app a)))
      (G.mapHom2 (B.hcomp (m₂.app a) (m₁.app a))) =
    C.vcomp (C.hcomp (G.mapHom2 (m₂.app a)) (G.mapHom2 (m₁.app a)))
      (C.eqToHom₂ (G.map_comp₁ (α₂.app a) (α₁.app a)))
  rw [G.map_hcomp, ← C.vcomp_assoc, eqToHom₂_symm_right, C.id_vcomp]

/-- Underlying `GrayCore` of `indexedGray K` for any `I`-indexed family `K : I → Strict2Cat`. -/
def indexedGrayCore {I : Type} (K : I → Strict2Cat) : GrayCore where
  Obj := I
  hom i j := PsNat2Cat (K i) (K j)
  id₁ i := Strict2Functor.id (K i)
  comp₁ G F := G.comp F
  id_comp₁ _ := rfl
  comp₁_id _ := rfl
  assoc₁ _ _ _ := rfl
  whiskerL₂ := fun {_ _ _} G {_ _} α => Strict2PsNat.whiskerL G α
  whiskerR₂ := fun {_ _ _} {_ _} β F => Strict2PsNat.whiskerR β F
  whiskerL₃ := fun {_ _ _} G {_ _ _ _} m => Strict2Mod.whiskerL G m
  whiskerR₃ := fun {_ _ _} {_ _ _ _} n F => Strict2Mod.whiskerR n F
  whiskerL₂_id := fun {_ _ _} G F => Strict2PsNat.whiskerL_id G F
  whiskerL₂_comp := fun {_ _ _} G {_ _ _} α₂ α₁ => Strict2PsNat.whiskerL_vcomp G α₂ α₁
  whiskerL₃_id := fun {_ _ _} G {_ _} α => Strict2Mod.ext fun a => G.map_id₂ (α.app a)
  whiskerL₃_vcomp := fun {_ _ _} G {_ _ _ _ _} m₂ m₁ => Strict2Mod.ext fun a => G.map_vcomp (m₂.app a) (m₁.app a)
  whiskerL₃_hcomp := fun {_ _ _} G {_ _ _ _ _ _ _} m₂ m₁ => indexedGray_whiskerL₃_hcomp G m₂ m₁
  whiskerR₂_id := fun {_ _ _} G F => Strict2PsNat.whiskerR_id G F
  whiskerR₂_comp := fun {_ _ _} {_ _ _} β₂ β₁ F => Strict2PsNat.whiskerR_vcomp β₂ β₁ F
  whiskerR₃_id := fun {_ _ _} {_ _} _ _ => rfl
  whiskerR₃_vcomp := fun {_ _ _} {_ _ _ _ _} _ _ _ => rfl
  whiskerR₃_hcomp := fun {_ _ c} {_ _ _ _ _ _ _} Ψ Φ F => Strict2Mod.ext fun x => by
    change (K c).vcomp ((K c).id₂ _) ((K c).hcomp (Ψ.app (F.mapObj x)) (Φ.app (F.mapObj x))) =
      (K c).vcomp ((K c).hcomp (Ψ.app (F.mapObj x)) (Φ.app (F.mapObj x))) ((K c).id₂ _)
    rw [(K c).id_vcomp, (K c).vcomp_id]
  id_whiskerL₂ := fun {_ _} {_ _} α => by
    change Strict2PsNat.vcomp (Strict2PsNat.id _) (Strict2PsNat.whiskerL (Strict2Functor.id _) α) =
      Strict2PsNat.vcomp α (Strict2PsNat.id _)
    erw [whiskerL_id_functor, Strict2PsNat.id_vcomp, Strict2PsNat.vcomp_id]
  whiskerR_id₂ := fun {_ _} {_ _} β => by
    change Strict2PsNat.vcomp (Strict2PsNat.id _) (Strict2PsNat.whiskerR β (Strict2Functor.id _)) =
      Strict2PsNat.vcomp β (Strict2PsNat.id _)
    exact (Strict2PsNat.id_vcomp β).trans (Strict2PsNat.vcomp_id β).symm
  comp_whiskerL₂ := fun {_ _ _ _} H G {_ _} α => by
    change Strict2PsNat.vcomp (Strict2PsNat.id _) (Strict2PsNat.whiskerL (H.comp G) α) =
      Strict2PsNat.vcomp (Strict2PsNat.whiskerL H (Strict2PsNat.whiskerL G α)) (Strict2PsNat.id _)
    erw [whiskerL_comp_functor, Strict2PsNat.id_vcomp, Strict2PsNat.vcomp_id]
  whiskerR_comp₂ := fun {_ _ _ _} {_ _} γ G F => by
    change Strict2PsNat.vcomp (Strict2PsNat.id _) (Strict2PsNat.whiskerR (Strict2PsNat.whiskerR γ G) F) =
      Strict2PsNat.vcomp (Strict2PsNat.whiskerR γ (G.comp F)) (Strict2PsNat.id _)
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm
  whisker_mid₂ := fun {_ _ _ _} H {_ _} β F => by
    change Strict2PsNat.vcomp (Strict2PsNat.id _) (Strict2PsNat.whiskerR (Strict2PsNat.whiskerL H β) F) =
      Strict2PsNat.vcomp (Strict2PsNat.whiskerL H (Strict2PsNat.whiskerR β F)) (Strict2PsNat.id _)
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm
  id_whiskerL₃ := fun {_ b} {_ _ _ _} Φ => Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerL, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact id_hcomp_conj (K b) (Φ.app x)
  whiskerR_id₃ := fun {_ b} {_ _ _ _} Ψ => Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact id_hcomp_conj (K b) (Ψ.app x)
  comp_whiskerL₃ := fun {_ _ _ d} H G {_ _ _ _} Φ => Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerL, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact id_hcomp_conj (K d) (H.mapHom2 (G.mapHom2 (Φ.app x)))
  whiskerR_comp₃ := fun {_ _ _ d} {_ _ _ _} Θ G F => Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact id_hcomp_conj (K d) (Θ.app (G.mapObj (F.mapObj x)))
  whisker_mid₃ := fun {_ _ _ d} H {_ _ _ _} Ψ F => Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact id_hcomp_conj (K d) (H.mapHom2 (Ψ.app (F.mapObj x)))

/-- Canonical forward Gray interchanger `Σ_{β, α}` in `2Cat_ps`:
component at `a` is `β.natHom (α.app a)`. -/
def Strict2Mod.inter {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) :
    Strict2Mod ((β.whiskerR F₂).vcomp (α.whiskerL G₁))
               ((α.whiskerL G₂).vcomp (β.whiskerR F₁)) where
  app a := β.natHom (α.app a)
  naturality {a b} f := by
    dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Strict2Functor.comp]
    simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_id_eqToHom₂, hcomp_eqToHom₂_id]
    simp only [C.vcomp_assoc]
    have hL := (β.nat_comp (α.app b) (F₁.mapHom f)).symm
    have hR := (β.nat_comp (F₂.mapHom f) (α.app a)).symm
    have hnat := β.nat_naturality (α.natHom f)
    rw [hL]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G₂.mapHom (F₂.mapHom f))) (β.natHom (α.app a))),
        ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (F₂.mapHom f))) (β.natHom (α.app a))) (C.eqToHom₂ _)),
        C.vcomp_assoc (C.hcomp (C.id₂ (G₂.mapHom (F₂.mapHom f))) (β.natHom (α.app a)))]
    rw [hR]
    simp only [C.vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_assoc]
    simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (G₂.mapHom2 (α.natHom f)) (C.id₂ (β.app (F₁.mapObj a)))) (β.natHom (B.comp₁ (α.app b) (F₁.mapHom f))),
        ← hnat]
    simp only [C.vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_assoc]
    repeat erw [eqToHom₂_vcomp_left]

private theorem strict2_inv_nat (C : Strict2Cat) {w x y z : C.Obj}
    {u₁ u₂ : C.Hom y z} {v₁ v₂ : C.Hom w x} {f₁ : C.Hom w y} {f₂ : C.Hom x z}
    (h₁ : C.Hom2 (C.comp₁ u₁ f₁) (C.comp₁ f₂ v₁))
    (h₂ : C.Hom2 (C.comp₁ u₂ f₁) (C.comp₁ f₂ v₂))
    (p : C.Hom2 u₁ u₂) (pInv : C.Hom2 u₂ u₁) (hp : C.vcomp p pInv = C.id₂ u₂)
    (q : C.Hom2 v₁ v₂) (qInv : C.Hom2 v₂ v₁) (hq : C.vcomp qInv q = C.id₂ v₁)
    (hnat : C.vcomp h₂ (C.hcomp p (C.id₂ f₁)) = C.vcomp (C.hcomp (C.id₂ f₂) q) h₁) :
    C.vcomp h₁ (C.hcomp pInv (C.id₂ f₁)) = C.vcomp (C.hcomp (C.id₂ f₂) qInv) h₂ := by
  have h1 := congrArg (fun t =>
    C.vcomp (C.hcomp (C.id₂ f₂) qInv) (C.vcomp t (C.hcomp pInv (C.id₂ f₁)))) hnat
  have hL : C.vcomp (C.vcomp h₂ (C.hcomp p (C.id₂ f₁))) (C.hcomp pInv (C.id₂ f₁)) = h₂ := by
    rw [C.vcomp_assoc, C.interchange, hp, C.id_vcomp, C.hcomp_id, C.vcomp_id]
  have hR : C.vcomp (C.hcomp (C.id₂ f₂) qInv)
      (C.vcomp (C.vcomp (C.hcomp (C.id₂ f₂) q) h₁) (C.hcomp pInv (C.id₂ f₁))) =
      C.vcomp h₁ (C.hcomp pInv (C.id₂ f₁)) := by
    rw [C.vcomp_assoc (C.hcomp (C.id₂ f₂) q),
        ← C.vcomp_assoc (C.hcomp (C.id₂ f₂) qInv),
        C.interchange, C.id_vcomp, hq, C.hcomp_id, C.id_vcomp]
  rw [hL, hR] at h1
  exact h1.symm

/-- Canonical inverse Gray interchanger `Σ⁻¹_{β, α}` in `2Cat_ps`:
component at `a` is `β.natInv (α.app a)`. -/
def Strict2Mod.interInv {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) :
    Strict2Mod ((α.whiskerL G₂).vcomp (β.whiskerR F₁))
               ((β.whiskerR F₂).vcomp (α.whiskerL G₁)) where
  app a := β.natInv (α.app a)
  naturality {a b} f :=
    strict2_inv_nat C
      (((β.whiskerR F₂).vcomp (α.whiskerL G₁)).natHom f)
      (((α.whiskerL G₂).vcomp (β.whiskerR F₁)).natHom f)
      (β.natHom (α.app b)) (β.natInv (α.app b)) (β.nat_hom_inv (α.app b))
      (β.natHom (α.app a)) (β.natInv (α.app a)) (β.nat_inv_hom (α.app a))
      ((Strict2Mod.inter β α).naturality f)

private theorem indexedGray_G2_app {A B C : Strict2Cat}
    {g g' : Strict2Functor B C} {f f' : Strict2Functor A B}
    {β β' : Strict2PsNat g g'} {α α' : Strict2PsNat f f'}
    (Ψ : Strict2Mod β β') (Φ : Strict2Mod α α') (x : A.Obj) :
    C.vcomp (C.hcomp (g'.mapHom2 (Φ.app x)) (Ψ.app (f.mapObj x))) (β.natHom (α.app x)) =
    C.vcomp (β'.natHom (α'.app x)) (C.hcomp (Ψ.app (f'.mapObj x)) (g.mapHom2 (Φ.app x))) := by
  have hL : C.hcomp (g'.mapHom2 (Φ.app x)) (Ψ.app (f.mapObj x)) =
      C.vcomp (C.hcomp (g'.mapHom2 (Φ.app x)) (C.id₂ (β'.app (f.mapObj x))))
        (C.hcomp (C.id₂ (g'.mapHom (α.app x))) (Ψ.app (f.mapObj x))) := by
    rw [C.interchange, C.vcomp_id, C.id_vcomp]
  have hR : C.hcomp (Ψ.app (f'.mapObj x)) (g.mapHom2 (Φ.app x)) =
      C.vcomp (C.hcomp (C.id₂ (β'.app (f'.mapObj x))) (g.mapHom2 (Φ.app x)))
        (C.hcomp (Ψ.app (f'.mapObj x)) (C.id₂ (g.mapHom (α.app x)))) := by
    rw [C.interchange, C.id_vcomp, C.vcomp_id]
  rw [hL, hR, C.vcomp_assoc, ← Ψ.naturality (α.app x),
      ← C.vcomp_assoc (C.hcomp (g'.mapHom2 (Φ.app x)) _),
      ← β'.nat_naturality (Φ.app x), C.vcomp_assoc]

private theorem indexedGray_G4_app {A B C : Strict2Cat}
    {g g' : Strict2Functor B C} (β : Strict2PsNat g g') (f : Strict2Functor A B) (x : A.Obj)
    (p1 : C.comp₁ (g'.mapHom (B.id₁ (f.mapObj x))) (β.app (f.mapObj x)) = β.app (f.mapObj x))
    (p2 : C.comp₁ (β.app (f.mapObj x)) (g.mapHom (B.id₁ (f.mapObj x))) = β.app (f.mapObj x)) :
    C.vcomp (C.eqToHom₂ p1) (β.natHom (B.id₁ (f.mapObj x))) = C.eqToHom₂ p2 := by
  have h := β.nat_id (f.mapObj x)
  have hc := congrArg (fun z => C.vcomp z (C.eqToHom₂
    ((congrArg (C.comp₁ (β.app (f.mapObj x))) (g.map_id₁ (f.mapObj x))).trans (C.comp₁_id (β.app (f.mapObj x)))))) h
  simp only [C.vcomp_assoc] at hc
  rw [eqToHom₂_symm_left, C.vcomp_id, C.id_vcomp] at hc
  exact hc

private theorem indexedGray_G6_app {A B C : Strict2Cat}
    {g g' : Strict2Functor B C} {f₁ f₂ f₃ : Strict2Functor A B}
    (β : Strict2PsNat g g') (α₂ : Strict2PsNat f₂ f₃) (α₁ : Strict2PsNat f₁ f₂) (x : A.Obj)
    (p1 : C.comp₁ (g'.mapHom (α₂.app x)) (C.comp₁ (g'.mapHom (α₁.app x)) (β.app (f₁.mapObj x))) =
          C.comp₁ (g'.mapHom (B.comp₁ (α₂.app x) (α₁.app x))) (β.app (f₁.mapObj x)))
    (p2 : C.comp₁ (C.comp₁ (g'.mapHom (α₂.app x)) (β.app (f₂.mapObj x))) (g.mapHom (α₁.app x)) =
          C.comp₁ (g'.mapHom (α₂.app x)) (C.comp₁ (β.app (f₂.mapObj x)) (g.mapHom (α₁.app x))))
    (p3 : C.comp₁ (β.app (f₃.mapObj x)) (g.mapHom (B.comp₁ (α₂.app x) (α₁.app x))) =
          C.comp₁ (C.comp₁ (β.app (f₃.mapObj x)) (g.mapHom (α₂.app x))) (g.mapHom (α₁.app x))) :
    β.natHom (B.comp₁ (α₂.app x) (α₁.app x)) =
      C.vcomp (C.eqToHom₂ p1)
        (C.vcomp (C.hcomp (C.id₂ (g'.mapHom (α₂.app x))) (β.natHom (α₁.app x)))
          (C.vcomp (C.eqToHom₂ p2)
            (C.vcomp (C.hcomp (β.natHom (α₂.app x)) (C.id₂ (g.mapHom (α₁.app x))))
              (C.eqToHom₂ p3)))) := by
  have h := β.nat_comp (α₂.app x) (α₁.app x)
  have hc := congrArg (fun z => C.vcomp
    (C.eqToHom₂ ((congrArg (fun u => C.comp₁ u (β.app (f₁.mapObj x))) (g'.map_comp₁ (α₂.app x) (α₁.app x))).trans (C.assoc₁ (g'.mapHom (α₂.app x)) (g'.mapHom (α₁.app x)) (β.app (f₁.mapObj x)))).symm)
    (C.vcomp z (C.eqToHom₂ ((C.assoc₁ (β.app (f₃.mapObj x)) (g.mapHom (α₂.app x)) (g.mapHom (α₁.app x))).trans (congrArg (C.comp₁ (β.app (f₃.mapObj x))) (g.map_comp₁ (α₂.app x) (α₁.app x)).symm)).symm))) h
  simp only [C.vcomp_assoc] at hc
  rw [← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ _), eqToHom₂_symm_left, C.id_vcomp,
      eqToHom₂_symm_right, C.vcomp_id] at hc
  exact hc

private theorem indexedGray_G7_app {A B C D : Strict2Cat}
    (h : Strict2Functor C D) {g g' : Strict2Functor B C} {f f' : Strict2Functor A B}
    (β : Strict2PsNat g g') (α : Strict2PsNat f f') (x : A.Obj)
    (p1 : D.comp₁ (D.id₁ (h.mapObj (g'.mapObj (f'.mapObj x))))
            (D.comp₁ (h.mapHom (g'.mapHom (α.app x))) (h.mapHom (β.app (f.mapObj x)))) =
          D.comp₁ (h.mapHom (C.comp₁ (g'.mapHom (α.app x)) (β.app (f.mapObj x))))
            (D.id₁ (h.mapObj (g.mapObj (f.mapObj x)))))
    (p2 : D.comp₁ (D.id₁ (h.mapObj (g'.mapObj (f'.mapObj x))))
            (D.comp₁ (h.mapHom (β.app (f'.mapObj x))) (h.mapHom (g.mapHom (α.app x)))) =
          D.comp₁ (h.mapHom (C.comp₁ (β.app (f'.mapObj x)) (g.mapHom (α.app x))))
            (D.id₁ (h.mapObj (g.mapObj (f.mapObj x))))) :
    D.vcomp (D.eqToHom₂ p1)
      (D.hcomp (D.id₂ (D.id₁ (h.mapObj (g'.mapObj (f'.mapObj x)))))
        (D.vcomp (D.eqToHom₂ (h.map_comp₁ (g'.mapHom (α.app x)) (β.app (f.mapObj x))))
          (D.vcomp (h.mapHom2 (β.natHom (α.app x)))
            (D.eqToHom₂ (h.map_comp₁ (β.app (f'.mapObj x)) (g.mapHom (α.app x))).symm)))) =
    D.vcomp (D.hcomp (h.mapHom2 (β.natHom (α.app x))) (D.id₂ (D.id₁ (h.mapObj (g.mapObj (f.mapObj x))))))
      (D.eqToHom₂ p2) := by
  simp only [hcomp_id_vcomp, hcomp_id_eqToHom₂]
  have hL := D.id_hcomp (h.mapHom2 (β.natHom (α.app x)))
  have hR := D.hcomp_id_right (h.mapHom2 (β.natHom (α.app x)))
  have hL' : D.hcomp (D.id₂ (D.id₁ _)) (h.mapHom2 (β.natHom (α.app x))) =
      D.vcomp (D.eqToHom₂ (D.id_comp₁ _).symm)
        (D.vcomp (h.mapHom2 (β.natHom (α.app x))) (D.eqToHom₂ (D.id_comp₁ _))) := by
    have hc := congrArg (fun z => D.vcomp (D.eqToHom₂ (D.id_comp₁ _).symm) z) hL
    rw [← D.vcomp_assoc, eqToHom₂_symm_left, D.id_vcomp] at hc
    exact hc
  have hR' : D.hcomp (h.mapHom2 (β.natHom (α.app x))) (D.id₂ (D.id₁ _)) =
      D.vcomp (D.eqToHom₂ (D.comp₁_id _).symm)
        (D.vcomp (h.mapHom2 (β.natHom (α.app x))) (D.eqToHom₂ (D.comp₁_id _))) := by
    have hc := congrArg (fun z => D.vcomp (D.eqToHom₂ (D.comp₁_id _).symm) z) hR
    rw [← D.vcomp_assoc, eqToHom₂_symm_left, D.id_vcomp] at hc
    exact hc
  rw [hL', hR']
  simp only [D.vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_assoc]
  repeat erw [eqToHom₂_vcomp_left]

/-- The `Type 0` Gray-category `indexedGray K` of an `I`-indexed family `K : I → Strict2Cat`
of strict 2-categories, with strict 2-functors as 1-cells, pseudonatural transformations as
2-cells, modifications as 3-cells, and the canonical Gray interchanger `Σ_{β, α}` satisfying
all nine Gray-category axioms **(G1)–(G9)**. -/
def indexedGray {I : Type} (K : I → Strict2Cat) : GrayCategory where
  toGrayCore := indexedGrayCore K
  inter := fun {_ _ _ _ _ _ _} β α => Strict2Mod.inter β α
  interInv := fun {_ _ _ _ _ _ _} β α => Strict2Mod.interInv β α
  inter_inv_comp := fun {_ _ _ _ _ _ _} β α => Strict2Mod.ext fun a => β.nat_inv_hom (α.app a)
  inter_comp_inv := fun {_ _ _ _ _ _ _} β α => Strict2Mod.ext fun a => β.nat_hom_inv (α.app a)
  inter_natural := fun {_ _ _ _ _ _ _ _ _ _ _} Ψ Φ => Strict2Mod.ext fun x =>
    indexedGray_G2_app Ψ Φ x
  inter_id_left := fun {a b c} g {_ _} α => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.inter]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact eqToHom₂_vcomp_left (K c) _ _
  inter_id_right := fun {a b c _ _} β f => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.inter]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact indexedGray_G4_app β f x _ _
  inter_comp_left := fun {a b c _ _ _ _ _} β₂ β₁ α => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.inter]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app,
         PsNat2Cat_whiskerR_app, PsNat2Cat_whiskerL_app]
    rfl
  inter_comp_right := fun {a b c _ _ _ _ _} β α₂ α₁ => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.inter]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app,
         PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app]
    exact indexedGray_G6_app β α₂ α₁ x _ _ _
  inter_whiskerL := fun {a b c d} h {_ _ _ _} β α => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.whiskerL, Strict2Mod.inter, GrayCore.eqToHom₂, Strict2CatCore.eqToHom₁]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app,
         PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app]
    exact indexedGray_G7_app h β α x _ _
  inter_whiskerR := fun {z a b c _ _ _ _} β α e => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.whiskerR, Strict2Mod.inter, GrayCore.eqToHom₂, Strict2CatCore.eqToHom₁]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app,
         PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app]
    exact id_hcomp_conj (K c) (β.natHom (α.app (e.mapObj x)))
  inter_whiskerMid := fun {a b c d _ _} γ g {_ _} α => Strict2Mod.ext fun x => by
    dsimp only [indexedGrayCore, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.inter, GrayCore.eqToHom₂, Strict2CatCore.eqToHom₁]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app,
         PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app]
    exact id_hcomp_conj (K d) (γ.natHom (g.mapHom (α.app x)))

end TriDHTT
