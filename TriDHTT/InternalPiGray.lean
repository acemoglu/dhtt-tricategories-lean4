/-
  TriDHTT — Strict-1-Cell / Σ-Natural-2-Cell Internal Hom (`GrayHom`) & Dependent Π-Types (`DepPiGray`)
  Formalises the strict-1-cell / Σ-natural-2-cell internal hom `GrayHom A B` (with
  Cartesian-product currying and pointwise evaluation) and internal dependent Π-types
  `Γ ⊢ Π (x : A), B(x)` over closed domains `A : GrayCategory` as display maps `GrayDisplay Γ`:
    1. `StrictGrayTrans F G`: strict Gray-natural transformations (1-cells of `GrayHom A B`).
    2. `GrayMod η θ`: Σ-natural 2-cell modifications satisfying `B.inter (comp b) (F.map₂ α) ≍
       B.interInv (G.map₂ α) (comp a)` (2-cells of `GrayHom A B`, resolving Obstruction D2
       via Gray-axioms G3–G9).
    3. `GrayPert μ μ'`: natural 3-cell perturbations (3-cells of `GrayHom A B`).
    4. `GrayHom A B : GrayCategory` (all 9 axioms G1–G9) and `GrayHom.toGPSTricategory`.
    5. Universal operations: `evalPt`, `constFun`, `postComp`, `curry`, with exact
       `curry_evalPt` (β) and `postComp_curry` naturality.
    6. `depPiDisplay Γ A B : GrayDisplay Γ` constructed as the strict pullback of
       `GrayHom.postComp B.proj` along `GrayHom.curry (id (Γ × A))`, with `DepPiGray.lam`,
       `DepPiGray.appPt`, exact `DepPiGray.betaPt`, and `depPiDisplay.toGPSTricategory`.
    7. Koszul non-degeneracy (`-1 ≠ +1`) witnesses inside `GrayHom` and `depPiDisplay`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.PiGray

namespace TriDHTT

/-! ## 1. Constructive `HEq` Bridge & Gray-Axiom Coherence Helpers -/

namespace InternalPiHelpers

theorem heq_of_eqToHom₁_conj {K : Strict2Cat} {u v u' v' : K.Obj}
    (hu : u = u') (hv : v = v') {x : K.Hom u v} {y : K.Hom u' v'}
    (h : K.comp₁ (K.eqToHom₁ hv) x = K.comp₁ y (K.eqToHom₁ hu)) : HEq x y := by
  cases hu; cases hv
  simp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁, K.id_comp₁, K.comp₁_id] at h
  subst h; exact HEq.rfl

theorem heq_of_eqToHom₂_conj_id {K : Strict2Cat} {u v : K.Obj}
    {x₁ x₂ y₁ y₂ : K.Hom u v} {Φ : K.Hom2 x₁ x₂} {Ψ : K.Hom2 y₁ y₂}
    (h1 : x₁ = y₁) (h2 : x₂ = y₂)
    (h : K.vcomp (K.eqToHom₂ h2) Φ = K.vcomp Ψ (K.eqToHom₂ h1)) : HEq Φ Ψ := by
  cases h1; cases h2
  simp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂, K.id_vcomp, K.vcomp_id] at h
  subst h; exact HEq.rfl

theorem heq_of_eqToHom₂_conj {K : Strict2Cat} {u v u' v' : K.Obj}
    (hu : u = u') (hv : v = v')
    {x₁ x₂ : K.Hom u v} {y₁ y₂ : K.Hom u' v'}
    {Φ : K.Hom2 x₁ x₂} {Ψ : K.Hom2 y₁ y₂}
    (h1 : K.comp₁ (K.eqToHom₁ hv) x₁ = K.comp₁ y₁ (K.eqToHom₁ hu))
    (h2 : K.comp₁ (K.eqToHom₁ hv) x₂ = K.comp₁ y₂ (K.eqToHom₁ hu))
    (h : K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.eqToHom₁ hv) Φ) =
         K.vcomp (K.whiskerR Ψ (K.eqToHom₁ hu)) (K.eqToHom₂ h1)) : HEq Φ Ψ := by
  cases hu; cases hv
  dsimp only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁] at h1 h2 h
  have hx1 : x₁ = y₁ := by rw [K.id_comp₁, K.comp₁_id] at h1; exact h1
  have hx2 : x₂ = y₂ := by rw [K.id_comp₁, K.comp₁_id] at h2; exact h2
  cases hx1; cases hx2
  have hL : K.vcomp (K.eqToHom₂ (K.id_comp₁ x₂)) (K.whiskerL (K.id₁ v) Φ) =
            K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ x₁)) := K.id_hcomp Φ
  have hR : K.vcomp (K.eqToHom₂ (K.comp₁_id x₂)) (K.whiskerR Ψ (K.id₁ u)) =
            K.vcomp Ψ (K.eqToHom₂ (K.comp₁_id x₁)) := K.hcomp_id_right Ψ
  have h_eq : Φ = Ψ := by
    have h1' := congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂))) h
    rw [← K.vcomp_assoc, K.vcomp_eqToHom₂_eq, hL,
        ← K.vcomp_assoc (K.eqToHom₂ (K.comp₁_id x₂)), hR, K.vcomp_assoc, K.vcomp_eqToHom₂_eq] at h1'
    have h2' := congrArg (fun z => K.vcomp z (K.eqToHom₂ (K.id_comp₁ x₁).symm)) h1'
    rw [K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_right, K.vcomp_id,
        K.vcomp_assoc, K.vcomp_eqToHom₂_cancel_right, K.vcomp_id] at h2'
    exact h2'
  subst h_eq; exact HEq.rfl

theorem heq_inv_of_heq {K : Strict2Cat} {x₁ x₂ y₁ y₂ : K.Obj}
    (hx₁ : x₁ = y₁) (hx₂ : x₂ = y₂)
    {α₁ β₁ : K.Hom x₁ x₂} {α₂ β₂ : K.Hom y₁ y₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    {Φ₁ : K.Hom2 α₁ β₁} {Ψ₁ : K.Hom2 β₁ α₁}
    {Φ₂ : K.Hom2 α₂ β₂} {Ψ₂ : K.Hom2 β₂ α₂}
    (hΦ : HEq Φ₁ Φ₂)
    (hinv₁ : K.vcomp Ψ₁ Φ₁ = K.id₂ α₁)
    (hinv₂ : K.vcomp Φ₂ Ψ₂ = K.id₂ β₂) :
    HEq Ψ₁ Ψ₂ := by
  subst hx₁; subst hx₂; cases hα; cases hβ; cases hΦ
  have h : Ψ₁ = Ψ₂ := by
    calc Ψ₁ = K.vcomp Ψ₁ (K.id₂ β₁) := (K.vcomp_id Ψ₁).symm
      _ = K.vcomp Ψ₁ (K.vcomp Φ₁ Ψ₂) := by rw [← hinv₂]
      _ = K.vcomp (K.vcomp Ψ₁ Φ₁) Ψ₂ := (K.vcomp_assoc Ψ₁ Φ₁ Ψ₂).symm
      _ = K.vcomp (K.id₂ α₁) Ψ₂ := by rw [hinv₁]
      _ = Ψ₂ := K.id_vcomp Ψ₂
  exact heq_of_eq h

theorem heq_vcomp_paste {K : Strict2Cat} {x₁ y₁ x₂ y₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    {a₁ b₁ c₁ d₁ e₁ f₁ : K.Hom x₁ y₁}
    {a₂ b₂ c₂ d₂ e₂ f₂ : K.Hom x₂ y₂}
    (heS₁ : a₁ = b₁) (heM₁ : c₁ = d₁) (heT₁ : e₁ = f₁)
    (heS₂ : a₂ = b₂) (heM₂ : c₂ = d₂) (heT₂ : e₂ = f₂)
    (hb : HEq b₁ b₂) (hc : HEq c₁ c₂) (he : HEq e₁ e₂)
    {L₁ : K.Hom2 b₁ c₁} {R₁ : K.Hom2 d₁ e₁}
    {L₂ : K.Hom2 b₂ c₂} {R₂ : K.Hom2 d₂ e₂}
    (hL : HEq L₁ L₂) (hR : HEq R₁ R₂) :
    HEq (K.vcomp (K.eqToHom₂ heT₁) (K.vcomp R₁ (K.vcomp (K.eqToHom₂ heM₁) (K.vcomp L₁ (K.eqToHom₂ heS₁)))))
        (K.vcomp (K.eqToHom₂ heT₂) (K.vcomp R₂ (K.vcomp (K.eqToHom₂ heM₂) (K.vcomp L₂ (K.eqToHom₂ heS₂))))) := by
  subst hx; subst hy; subst heS₁; subst heM₁; subst heT₁; subst heS₂; subst heM₂; subst heT₂
  cases hb; cases hc; cases he; cases hL; cases hR
  exact HEq.rfl

theorem s2_id₁_heq {K : Strict2Cat} {x₁ x₂ : K.Obj}
    (hx : x₁ = x₂) :
    HEq (K.id₁ x₁) (K.id₁ x₂) := by
  subst hx; exact HEq.rfl

theorem s2_id₂_heq {K : Strict2Cat} {x₁ y₁ x₂ y₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    {a₁ : K.Hom x₁ y₁} {a₂ : K.Hom x₂ y₂}
    (ha : HEq a₁ a₂) :
    HEq (K.id₂ a₁) (K.id₂ a₂) := by
  subst hx; subst hy; cases ha; exact HEq.rfl

theorem func_map₂_heq {A B : GrayCategory} (P : StrictGrayFunctor A B)
    {a b : A.Obj} {f₁ f₁' f₂ f₂' : A.Hom₁ a b}
    (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {α₁ : A.Hom₂ f₁ f₁'} {α₂ : A.Hom₂ f₂ f₂'}
    (hα : HEq α₁ α₂) :
    HEq (P.map₂ α₁) (P.map₂ α₂) := by
  subst hf; subst hf'; cases hα; exact HEq.rfl

theorem func_map₃_heq {A B : GrayCategory} (P : StrictGrayFunctor A B)
    {a b : A.Obj} {f₁ f₁' f₂ f₂' : A.Hom₁ a b}
    (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {α₁ α₁' : A.Hom₂ f₁ f₁'} {α₂ α₂' : A.Hom₂ f₂ f₂'}
    (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂')
    {Φ₁ : A.Hom₃ α₁ α₁'} {Φ₂ : A.Hom₃ α₂ α₂'}
    (hΦ : HEq Φ₁ Φ₂) :
    HEq (P.map₃ Φ₁) (P.map₃ Φ₂) := by
  subst hf; subst hf'; cases hα; cases hα'; cases hΦ; exact HEq.rfl

theorem prod_hom₂_heq {A B : GrayCategory}
    {a₁ a₂ : A.Obj} {b₁ b₂ : B.Obj}
    {f₁ f₁' f₂ f₂' : A.Hom₁ a₁ a₂} {g₁ g₁' g₂ g₂' : B.Hom₁ b₁ b₂}
    (hf : f₁ = f₂) (hf' : f₁' = f₂') (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {α₁ : A.Hom₂ f₁ f₁'} {α₂ : A.Hom₂ f₂ f₂'}
    {β₁ : B.Hom₂ g₁ g₁'} {β₂ : B.Hom₂ g₂ g₂'}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (⟨α₁, β₁⟩ : (GrayCategory.prod A B).Hom₂ (⟨f₁, g₁⟩ : (GrayCategory.prod A B).Hom₁ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩) ⟨f₁', g₁'⟩)
        (⟨α₂, β₂⟩ : (GrayCategory.prod A B).Hom₂ (⟨f₂, g₂⟩ : (GrayCategory.prod A B).Hom₁ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩) ⟨f₂', g₂'⟩) := by
  subst hf; subst hf'; subst hg; subst hg'; cases hα; cases hβ; exact HEq.rfl

theorem prod_hom₃_heq {A B : GrayCategory}
    {a₁ a₂ : A.Obj} {b₁ b₂ : B.Obj}
    {f₁ f₁' f₂ f₂' : A.Hom₁ a₁ a₂} {g₁ g₁' g₂ g₂' : B.Hom₁ b₁ b₂}
    (hf : f₁ = f₂) (hf' : f₁' = f₂') (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {α₁ α₁' : A.Hom₂ f₁ f₁'} {α₂ α₂' : A.Hom₂ f₂ f₂'}
    {β₁ β₁' : B.Hom₂ g₁ g₁'} {β₂ β₂' : B.Hom₂ g₂ g₂'}
    (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂') (hβ : HEq β₁ β₂) (hβ' : HEq β₁' β₂')
    {Φ₁ : A.Hom₃ α₁ α₁'} {Φ₂ : A.Hom₃ α₂ α₂'}
    {Ψ₁ : B.Hom₃ β₁ β₁'} {Ψ₂ : B.Hom₃ β₂ β₂'}
    (hΦ : HEq Φ₁ Φ₂) (hΨ : HEq Ψ₁ Ψ₂) :
    HEq (⟨Φ₁, Ψ₁⟩ : (GrayCategory.prod A B).Hom₃
          (⟨α₁, β₁⟩ : (GrayCategory.prod A B).Hom₂ (⟨f₁, g₁⟩ : (GrayCategory.prod A B).Hom₁ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩) ⟨f₁', g₁'⟩) ⟨α₁', β₁'⟩)
        (⟨Φ₂, Ψ₂⟩ : (GrayCategory.prod A B).Hom₃
          (⟨α₂, β₂⟩ : (GrayCategory.prod A B).Hom₂ (⟨f₂, g₂⟩ : (GrayCategory.prod A B).Hom₁ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩) ⟨f₂', g₂'⟩) ⟨α₂', β₂'⟩) := by
  subst hf; subst hf'; subst hg; subst hg'
  cases hα; cases hα'; cases hβ; cases hβ'; cases hΦ; cases hΨ; exact HEq.rfl

theorem s2_vcomp_heq {K : Strict2Cat} {x₁ y₁ x₂ y₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    {a₁ b₁ c₁ : K.Hom x₁ y₁} {a₂ b₂ c₂ : K.Hom x₂ y₂}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) (hc : HEq c₁ c₂)
    {Ψ₁ : K.Hom2 b₁ c₁} {Φ₁ : K.Hom2 a₁ b₁}
    {Ψ₂ : K.Hom2 b₂ c₂} {Φ₂ : K.Hom2 a₂ b₂}
    (hΨ : HEq Ψ₁ Ψ₂) (hΦ : HEq Φ₁ Φ₂) :
    HEq (K.vcomp Ψ₁ Φ₁) (K.vcomp Ψ₂ Φ₂) := by
  subst hx; subst hy; cases ha; cases hb; cases hc; cases hΨ; cases hΦ; exact HEq.rfl

theorem s2_hcomp_heq {K : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {β₁ β₁' : K.Hom y₁ z₁} {α₁ α₁' : K.Hom x₁ y₁}
    {β₂ β₂' : K.Hom y₂ z₂} {α₂ α₂' : K.Hom x₂ y₂}
    (hβ : HEq β₁ β₂) (hβ' : HEq β₁' β₂') (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂')
    {Ψ₁ : K.Hom2 β₁ β₁'} {Φ₁ : K.Hom2 α₁ α₁'}
    {Ψ₂ : K.Hom2 β₂ β₂'} {Φ₂ : K.Hom2 α₂ α₂'}
    (hΨ : HEq Ψ₁ Ψ₂) (hΦ : HEq Φ₁ Φ₂) :
    HEq (K.hcomp Ψ₁ Φ₁) (K.hcomp Ψ₂ Φ₂) := by
  subst hx; subst hy; subst hz
  cases hβ; cases hβ'; cases hα; cases hα'; cases hΨ; cases hΦ; exact HEq.rfl

theorem s2_whiskerL_heq {K : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {β₁ : K.Hom y₁ z₁} {β₂ : K.Hom y₂ z₂} (hβ : HEq β₁ β₂)
    {α₁ α₁' : K.Hom x₁ y₁} {α₂ α₂' : K.Hom x₂ y₂}
    (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂')
    {Φ₁ : K.Hom2 α₁ α₁'} {Φ₂ : K.Hom2 α₂ α₂'} (hΦ : HEq Φ₁ Φ₂) :
    HEq (K.whiskerL β₁ Φ₁) (K.whiskerL β₂ Φ₂) := by
  subst hx; subst hy; subst hz; cases hβ; cases hα; cases hα'; cases hΦ; exact HEq.rfl

theorem s2_whiskerR_heq {K : Strict2Cat} {x₁ y₁ z₁ x₂ y₂ z₂ : K.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {β₁ β₁' : K.Hom y₁ z₁} {β₂ β₂' : K.Hom y₂ z₂}
    (hβ : HEq β₁ β₂) (hβ' : HEq β₁' β₂')
    {Ψ₁ : K.Hom2 β₁ β₁'} {Ψ₂ : K.Hom2 β₂ β₂'} (hΨ : HEq Ψ₁ Ψ₂)
    {α₁ : K.Hom x₁ y₁} {α₂ : K.Hom x₂ y₂} (hα : HEq α₁ α₂) :
    HEq (K.whiskerR Ψ₁ α₁) (K.whiskerR Ψ₂ α₂) := by
  subst hx; subst hy; subst hz; cases hβ; cases hβ'; cases hΨ; cases hα; exact HEq.rfl

theorem gray_comp₁_heq_same {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (hg : g₁ = g₂) (hf : f₁ = f₂) : G.comp₁ g₁ f₁ = G.comp₁ g₂ f₂ := by
  subst hg; subst hf; rfl

theorem gray_vcomp₂_heq {G : GrayCategory} {a b : G.Obj}
    {f₁ g₁ h₁ f₂ g₂ h₂ : G.Hom₁ a b}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    {β₁ : G.Hom₂ g₁ h₁} {α₁ : G.Hom₂ f₁ g₁}
    {β₂ : G.Hom₂ g₂ h₂} {α₂ : G.Hom₂ f₂ g₂}
    (hβ : HEq β₁ β₂) (hα : HEq α₁ α₂) :
    HEq ((G.hom a b).comp₁ β₁ α₁) ((G.hom a b).comp₁ β₂ α₂) := by
  subst hf; subst hg; subst hh; cases hβ; cases hα; exact HEq.rfl

theorem gray_whiskerL₂_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (hg : g₁ = g₂)
    {f₁ f₁' f₂ f₂' : G.Hom₁ a b} (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {α₁ : G.Hom₂ f₁ f₁'} {α₂ : G.Hom₂ f₂ f₂'} (hα : HEq α₁ α₂) :
    HEq (G.whiskerL₂ g₁ α₁) (G.whiskerL₂ g₂ α₂) := by
  subst hg; subst hf; subst hf'; cases hα; exact HEq.rfl

theorem gray_whiskerR₂_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₁' g₂ g₂' : G.Hom₁ b c} (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {β₁ : G.Hom₂ g₁ g₁'} {β₂ : G.Hom₂ g₂ g₂'} (hβ : HEq β₁ β₂)
    {f₁ f₂ : G.Hom₁ a b} (hf : f₁ = f₂) :
    HEq (G.whiskerR₂ β₁ f₁) (G.whiskerR₂ β₂ f₂) := by
  subst hg; subst hg'; cases hβ; subst hf; exact HEq.rfl

theorem gray_whiskerL₃_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (hg : g₁ = g₂)
    {f₁ f₁' f₂ f₂' : G.Hom₁ a b} (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {α₁ α₁' : G.Hom₂ f₁ f₁'} {α₂ α₂' : G.Hom₂ f₂ f₂'}
    (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂')
    {Φ₁ : G.Hom₃ α₁ α₁'} {Φ₂ : G.Hom₃ α₂ α₂'} (hΦ : HEq Φ₁ Φ₂) :
    HEq (G.whiskerL₃ g₁ Φ₁) (G.whiskerL₃ g₂ Φ₂) := by
  subst hg; subst hf; subst hf'; cases hα; cases hα'; cases hΦ; exact HEq.rfl

theorem gray_whiskerR₃_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₁' g₂ g₂' : G.Hom₁ b c} (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {β₁ β₁' : G.Hom₂ g₁ g₁'} {β₂ β₂' : G.Hom₂ g₂ g₂'}
    (hβ : HEq β₁ β₂) (hβ' : HEq β₁' β₂')
    {Ψ₁ : G.Hom₃ β₁ β₁'} {Ψ₂ : G.Hom₃ β₂ β₂'} (hΨ : HEq Ψ₁ Ψ₂)
    {f₁ f₂ : G.Hom₁ a b} (hf : f₁ = f₂) :
    HEq (G.whiskerR₃ Ψ₁ f₁) (G.whiskerR₃ Ψ₂ f₂) := by
  subst hg; subst hg'; cases hβ; cases hβ'; cases hΨ; subst hf; exact HEq.rfl

theorem gray_inter_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₁' g₂ g₂' : G.Hom₁ b c} (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {f₁ f₁' f₂ f₂' : G.Hom₁ a b} (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {β₁ : G.Hom₂ g₁ g₁'} {β₂ : G.Hom₂ g₂ g₂'} (hβ : HEq β₁ β₂)
    {α₁ : G.Hom₂ f₁ f₁'} {α₂ : G.Hom₂ f₂ f₂'} (hα : HEq α₁ α₂) :
    HEq (G.inter β₁ α₁) (G.inter β₂ α₂) := by
  subst hg; subst hg'; subst hf; subst hf'; cases hβ; cases hα; exact HEq.rfl

theorem gray_interInv_heq {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₁' g₂ g₂' : G.Hom₁ b c} (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {f₁ f₁' f₂ f₂' : G.Hom₁ a b} (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {β₁ : G.Hom₂ g₁ g₁'} {β₂ : G.Hom₂ g₂ g₂'} (hβ : HEq β₁ β₂)
    {α₁ : G.Hom₂ f₁ f₁'} {α₂ : G.Hom₂ f₂ f₂'} (hα : HEq α₁ α₂) :
    HEq (G.interInv β₁ α₁) (G.interInv β₂ α₂) := by
  subst hg; subst hg'; subst hf; subst hf'; cases hβ; cases hα; exact HEq.rfl

-- HEq versions of cubical whiskering laws
theorem heq_id_whiskerL₂ (G : GrayCategory) {a b : G.Obj} {f f' : G.Hom₁ a b}
    (α : G.Hom₂ f f') : HEq (G.whiskerL₂ (G.id₁ b) α) α :=
  heq_of_eqToHom₁_conj (G.id_comp₁ f) (G.id_comp₁ f') (G.id_whiskerL₂ α)

theorem heq_whiskerR_id₂ (G : GrayCategory) {a b : G.Obj} {g g' : G.Hom₁ a b}
    (β : G.Hom₂ g g') : HEq (G.whiskerR₂ β (G.id₁ a)) β :=
  heq_of_eqToHom₁_conj (G.comp₁_id g) (G.comp₁_id g') (G.whiskerR_id₂ β)

theorem heq_comp_whiskerL₂ (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    HEq (G.whiskerL₂ (G.comp₁ h g) α) (G.whiskerL₂ h (G.whiskerL₂ g α)) :=
  heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h g f') (G.comp_whiskerL₂ h g α)

theorem heq_whiskerR_comp₂ (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    HEq (G.whiskerR₂ (G.whiskerR₂ γ g) f) (G.whiskerR₂ γ (G.comp₁ g f)) :=
  heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h' g f) (G.whiskerR_comp₂ γ g f)

theorem heq_whisker_mid₂ (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    HEq (G.whiskerR₂ (G.whiskerL₂ h β) f) (G.whiskerL₂ h (G.whiskerR₂ β f)) :=
  heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h g' f) (G.whisker_mid₂ h β f)

theorem heq_id_whiskerL₃ (G : GrayCategory) {a b : G.Obj} {f f' : G.Hom₁ a b}
    {α α' : G.Hom₂ f f'} (Φ : G.Hom₃ α α') :
    HEq (G.whiskerL₃ (G.id₁ b) Φ) Φ :=
  heq_of_eqToHom₂_conj (G.id_comp₁ f) (G.id_comp₁ f')
    (G.id_whiskerL₂ α) (G.id_whiskerL₂ α') (G.id_whiskerL₃ Φ)

theorem heq_whiskerR_id₃ (G : GrayCategory) {a b : G.Obj} {g g' : G.Hom₁ a b}
    {β β' : G.Hom₂ g g'} (Ψ : G.Hom₃ β β') :
    HEq (G.whiskerR₃ Ψ (G.id₁ a)) Ψ :=
  heq_of_eqToHom₂_conj (G.comp₁_id g) (G.comp₁_id g')
    (G.whiskerR_id₂ β) (G.whiskerR_id₂ β') (G.whiskerR_id₃ Ψ)

theorem heq_comp_whiskerL₃ (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
    {α α' : G.Hom₂ f f'} (Φ : G.Hom₃ α α') :
    HEq (G.whiskerL₃ (G.comp₁ h g) Φ) (G.whiskerL₃ h (G.whiskerL₃ g Φ)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ h g f) (G.assoc₁ h g f')
    (G.comp_whiskerL₂ h g α) (G.comp_whiskerL₂ h g α') (G.comp_whiskerL₃ h g Φ)

theorem heq_whiskerR_comp₃ (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} {γ γ' : G.Hom₂ h h'} (Θ : G.Hom₃ γ γ')
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    HEq (G.whiskerR₃ (G.whiskerR₃ Θ g) f) (G.whiskerR₃ Θ (G.comp₁ g f)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ h g f) (G.assoc₁ h' g f)
    (G.whiskerR_comp₂ γ g f) (G.whiskerR_comp₂ γ' g f) (G.whiskerR_comp₃ Θ g f)

theorem heq_whisker_mid₃ (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c}
    {β β' : G.Hom₂ g g'} (Ψ : G.Hom₃ β β') (f : G.Hom₁ a b) :
    HEq (G.whiskerR₃ (G.whiskerL₃ h Ψ) f) (G.whiskerL₃ h (G.whiskerR₃ Ψ f)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ h g f) (G.assoc₁ h g' f)
    (G.whisker_mid₂ h β f) (G.whisker_mid₂ h β' f) (G.whisker_mid₃ h Ψ f)

theorem heq_whiskerL₃_hcomp (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ f₂ f₃} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) :
    HEq (G.whiskerL₃ g ((G.hom a b).hcomp Ψ Φ))
        ((G.hom a c).hcomp (G.whiskerL₃ g Ψ) (G.whiskerL₃ g Φ)) :=
  heq_of_eqToHom₂_conj_id (G.whiskerL₂_comp g β₁ α₁) (G.whiskerL₂_comp g β₂ α₂)
    (G.whiskerL₃_hcomp g Ψ Φ)

theorem heq_whiskerR₃_hcomp (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₂ g₃} {α₁ α₂ : G.Hom₂ g₁ g₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) (f : G.Hom₁ a b) :
    HEq (G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f)
        ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Φ f)) :=
  heq_of_eqToHom₂_conj_id (G.whiskerR₂_comp β₁ α₁ f) (G.whiskerR₂_comp β₂ α₂ f)
    (G.whiskerR₃_hcomp Ψ Φ f)

-- HEq versions of Gray interchanger axioms (G3, G4, G7, G8, G9) and their inverses
theorem heq_inter_id_left (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    HEq (G.inter ((G.hom b c).id₁ g) α) ((G.hom a c).id₂ (G.whiskerL₂ g α)) := by
  apply heq_of_eqToHom₂_conj_id (G.interSrc_id_left g α) (G.interTgt_id_left g α)
  rw [(G.hom a c).id_vcomp]
  exact G.inter_id_left g α

theorem heq_inter_id_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    HEq (G.inter β ((G.hom a b).id₁ f)) ((G.hom a c).id₂ (G.whiskerR₂ β f)) := by
  apply heq_of_eqToHom₂_conj_id (G.interSrc_id_right β f) (G.interTgt_id_right β f)
  rw [(G.hom a c).id_vcomp]
  exact G.inter_id_right β f

theorem heq_interInv_id_left (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    HEq (G.interInv ((G.hom b c).id₁ g) α) ((G.hom a c).id₂ (G.whiskerL₂ g α)) :=
  heq_inv_of_heq rfl rfl (heq_of_eq (G.interSrc_id_left g α)) (heq_of_eq (G.interTgt_id_left g α))
    (heq_inter_id_left G g α) (G.inter_inv_comp _ _) ((G.hom a c).id_vcomp _)

theorem heq_interInv_id_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    HEq (G.interInv β ((G.hom a b).id₁ f)) ((G.hom a c).id₂ (G.whiskerR₂ β f)) :=
  heq_inv_of_heq rfl rfl (heq_of_eq (G.interSrc_id_right β f)) (heq_of_eq (G.interTgt_id_right β f))
    (heq_inter_id_right G β f) (G.inter_inv_comp _ _) ((G.hom a c).id_vcomp _)

theorem heq_inter_whiskerL (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    HEq (G.inter (G.whiskerL₂ h β) α) (G.whiskerL₃ h (G.inter β α)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ h g f) (G.assoc₁ h g' f')
    (G.interSrc_whiskerL h β α) (G.interTgt_whiskerL h β α) (G.inter_whiskerL h β α)

theorem heq_inter_whiskerR (G : GrayCategory) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') (e : G.Hom₁ z a) :
    HEq (G.whiskerR₃ (G.inter β α) e) (G.inter β (G.whiskerR₂ α e)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ g f e) (G.assoc₁ g' f' e)
    (G.interSrc_whiskerR β α e) (G.interTgt_whiskerR β α e) (G.inter_whiskerR β α e)

theorem heq_inter_whiskerMid (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    HEq (G.inter (G.whiskerR₂ γ g) α) (G.inter γ (G.whiskerL₂ g α)) :=
  heq_of_eqToHom₂_conj (G.assoc₁ h g f) (G.assoc₁ h' g f')
    (G.interSrc_whiskerMid γ g α) (G.interTgt_whiskerMid γ g α) (G.inter_whiskerMid γ g α)

theorem heq_interInv_whiskerL (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    HEq (G.interInv (G.whiskerL₂ h β) α) (G.whiskerL₃ h (G.interInv β α)) :=
  heq_inv_of_heq (G.assoc₁ h g f) (G.assoc₁ h g' f')
    (heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h g' f') (G.interSrc_whiskerL h β α))
    (heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h g' f') (G.interTgt_whiskerL h β α))
    (heq_inter_whiskerL G h β α) (G.inter_inv_comp _ _)
    (by rw [← G.whiskerL₃_vcomp, G.inter_comp_inv, G.whiskerL₃_id])

theorem heq_interInv_whiskerR (G : GrayCategory) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') (e : G.Hom₁ z a) :
    HEq (G.whiskerR₃ (G.interInv β α) e) (G.interInv β (G.whiskerR₂ α e)) :=
  heq_inv_of_heq (G.assoc₁ g f e) (G.assoc₁ g' f' e)
    (heq_of_eqToHom₁_conj (G.assoc₁ g f e) (G.assoc₁ g' f' e) (G.interSrc_whiskerR β α e))
    (heq_of_eqToHom₁_conj (G.assoc₁ g f e) (G.assoc₁ g' f' e) (G.interTgt_whiskerR β α e))
    (heq_inter_whiskerR G β α e)
    (by rw [← G.whiskerR₃_vcomp, G.inter_inv_comp, G.whiskerR₃_id])
    (G.inter_comp_inv _ _)

theorem heq_interInv_whiskerMid (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    HEq (G.interInv (G.whiskerR₂ γ g) α) (G.interInv γ (G.whiskerL₂ g α)) :=
  heq_inv_of_heq (G.assoc₁ h g f) (G.assoc₁ h' g f')
    (heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h' g f') (G.interSrc_whiskerMid γ g α))
    (heq_of_eqToHom₁_conj (G.assoc₁ h g f) (G.assoc₁ h' g f') (G.interTgt_whiskerMid γ g α))
    (heq_inter_whiskerMid G γ g α) (G.inter_inv_comp _ _) (G.inter_comp_inv _ _)

/-- Inverse of (G6): vertical composite in the second argument for `Σ⁻¹`. -/
theorem interInv_comp_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.interInv β ((G.hom a b).comp₁ α₂ α₁) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
        ((G.hom a c).vcomp
          ((G.hom a c).whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
          ((G.hom a c).vcomp
            ((G.hom a c).eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
            ((G.hom a c).vcomp
              ((G.hom a c).whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
              ((G.hom a c).eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))) := by
  let K := G.hom a c
  let rhs := K.vcomp (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
    (K.vcomp (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
      (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
        (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
          (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm))))
  have hcomp : K.vcomp (G.inter β ((G.hom a b).comp₁ α₂ α₁)) rhs =
      K.id₂ (G.interTgt β ((G.hom a b).comp₁ α₂ α₁)) := by
    rw [G.inter_comp_right β α₂ α₁]
    dsimp only [rhs]
    have hL : K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
        (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁)) =
        K.id₂ _ := by
      unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL
      rw [K.interchange, K.id_vcomp, G.inter_comp_inv, K.hcomp_id]
    have hR : K.vcomp (K.whiskerR (G.inter β α₂) (G.whiskerL₂ g α₁))
        (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁)) =
        K.id₂ _ := by
      unfold Strict2Cat.whiskerR Strict2CatCore.whiskerR
      rw [K.interchange, G.inter_comp_inv, K.id_vcomp, K.hcomp_id]
    have hS := K.vcomp_eqToHom₂_cancel_right (G.interSrc_comp_right β α₂ α₁)
    have hM := K.vcomp_eqToHom₂_cancel_right (G.interMid_comp_right β α₂ α₁)
    have hT := K.vcomp_eqToHom₂_cancel_right (G.interTgt_comp_right β α₂ α₁)
    calc K.vcomp (K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
              (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁))
                (K.vcomp (K.whiskerR (G.inter β α₂) (G.whiskerL₂ g α₁))
                  (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁))))))
          (K.vcomp (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm)
            (K.vcomp (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
              (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
                (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
                  (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))))
      _ = K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
              (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁))
                (K.vcomp (K.whiskerR (G.inter β α₂) (G.whiskerL₂ g α₁))
                  (K.vcomp (K.vcomp (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁))
                      (K.eqToHom₂ (G.interSrc_comp_right β α₂ α₁).symm))
                    (K.vcomp (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁))
                      (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
                        (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
                          (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))))))) := by
          simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
              (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁))
                (K.vcomp (K.vcomp (K.whiskerR (G.inter β α₂) (G.whiskerL₂ g α₁))
                    (K.whiskerR (G.interInv β α₂) (G.whiskerL₂ g α₁)))
                  (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm)
                    (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
                      (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))))) := by
          rw [hS, K.id_vcomp]; simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
              (K.vcomp (K.vcomp (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁))
                  (K.eqToHom₂ (G.interMid_comp_right β α₂ α₁).symm))
                (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁))
                  (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)))) := by
          rw [hR, K.id_vcomp]; simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.vcomp (K.vcomp (K.whiskerL (G.whiskerL₂ g' α₂) (G.inter β α₁))
                (K.whiskerL (G.whiskerL₂ g' α₂) (G.interInv β α₁)))
              (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm)) := by
          rw [hM, K.id_vcomp]; simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁))
            (K.eqToHom₂ (G.interTgt_comp_right β α₂ α₁).symm) := by
          rw [hL, K.id_vcomp]
      _ = K.id₂ (G.interTgt β ((G.hom a b).comp₁ α₂ α₁)) := hT
  calc G.interInv β ((G.hom a b).comp₁ α₂ α₁)
      = K.vcomp (G.interInv β ((G.hom a b).comp₁ α₂ α₁))
          (K.id₂ (G.interTgt β ((G.hom a b).comp₁ α₂ α₁))) := (K.vcomp_id _).symm
    _ = K.vcomp (G.interInv β ((G.hom a b).comp₁ α₂ α₁))
          (K.vcomp (G.inter β ((G.hom a b).comp₁ α₂ α₁)) rhs) := by rw [← hcomp]
    _ = K.vcomp (K.vcomp (G.interInv β ((G.hom a b).comp₁ α₂ α₁))
          (G.inter β ((G.hom a b).comp₁ α₂ α₁))) rhs := (K.vcomp_assoc _ _ _).symm
    _ = K.vcomp (K.id₂ _) rhs := by rw [G.inter_inv_comp]
    _ = rhs := K.id_vcomp _

theorem nat_square_congr (K : Strict2Cat)
    {x₁ x₂ y₁ y₂ : K.Obj} {q₁ q₂ : K.Hom x₂ y₂} {p₁ p₂ : K.Hom x₁ y₁}
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    {A₁ A₂ : K.Hom x₁ x₂} {B₁ B₂ : K.Hom y₁ y₂}
    {Φ : K.Hom2 A₁ A₂} {Ψ : K.Hom2 B₁ B₂}
    {h1 : K.comp₁ q₁ A₁ = K.comp₁ B₁ p₁} {h2 : K.comp₁ q₁ A₂ = K.comp₁ B₂ p₁}
    {h1' : K.comp₁ q₂ A₁ = K.comp₁ B₁ p₂} {h2' : K.comp₁ q₂ A₂ = K.comp₁ B₂ p₂}
    (h : K.vcomp (K.eqToHom₂ h2') (K.whiskerL q₂ Φ) = K.vcomp (K.whiskerR Ψ p₂) (K.eqToHom₂ h1')) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL q₁ Φ) = K.vcomp (K.whiskerR Ψ p₁) (K.eqToHom₂ h1) := by
  cases hq; cases hp; exact h

end InternalPiHelpers

open InternalPiHelpers

/-! ## 2. Cells of the Internal Function Space `GrayHom A B` -/

/-- **1-Cells of `GrayHom A B` (`StrictGrayTrans F G`):**
Strict Gray-natural transformations between strict Gray-functors `F, G : A → B`. -/
structure StrictGrayTrans {A B : GrayCategory} (F G : StrictGrayFunctor A B) where
  comp : (a : A.Obj) → B.Hom₁ (F.map₀ a) (G.map₀ a)
  nat₁ : ∀ {a b : A.Obj} (f : A.Hom₁ a b),
    B.comp₁ (comp b) (F.map₁ f) = B.comp₁ (G.map₁ f) (comp a)
  nat₂ : ∀ {a b : A.Obj} {f f' : A.Hom₁ a b} (α : A.Hom₂ f f'),
    HEq (B.whiskerL₂ (comp b) (F.map₂ α)) (B.whiskerR₂ (G.map₂ α) (comp a))
  nat₃ : ∀ {a b : A.Obj} {f f' : A.Hom₁ a b} {α α' : A.Hom₂ f f'} (Φ : A.Hom₃ α α'),
    HEq (B.whiskerL₃ (comp b) (F.map₃ Φ)) (B.whiskerR₃ (G.map₃ Φ) (comp a))

namespace StrictGrayTrans

theorem ext {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} (h : ∀ a, η.comp a = θ.comp a) : η = θ := by
  cases η; cases θ; simp only at h
  have hc : _ = _ := funext h
  subst hc; rfl

/-- Identity Gray-natural transformation `id₁ F : F → F`. -/
def id {A B : GrayCategory} (F : StrictGrayFunctor A B) : StrictGrayTrans F F where
  comp a := B.id₁ (F.map₀ a)
  nat₁ f := by rw [B.id_comp₁, B.comp₁_id]
  nat₂ α := (heq_id_whiskerL₂ B (F.map₂ α)).trans (heq_whiskerR_id₂ B (F.map₂ α)).symm
  nat₃ Φ := (heq_id_whiskerL₃ B (F.map₃ Φ)).trans (heq_whiskerR_id₃ B (F.map₃ Φ)).symm

/-- Vertical composition of Gray-natural transformations `θ ∘ η : F → H`. -/
def compTrans {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    (θ : StrictGrayTrans G H) (η : StrictGrayTrans F G) : StrictGrayTrans F H where
  comp a := B.comp₁ (θ.comp a) (η.comp a)
  nat₁ f := by
    rw [B.assoc₁, η.nat₁ f, ← B.assoc₁, θ.nat₁ f, B.assoc₁]
  nat₂ {a b f f'} α :=
    (heq_comp_whiskerL₂ B (θ.comp b) (η.comp b) (F.map₂ α)).trans <|
    (gray_whiskerL₂_heq rfl (η.nat₁ f) (η.nat₁ f') (η.nat₂ α)).trans <|
    (heq_whisker_mid₂ B (θ.comp b) (G.map₂ α) (η.comp a)).symm.trans <|
    (gray_whiskerR₂_heq (θ.nat₁ f) (θ.nat₁ f') (θ.nat₂ α) rfl).trans <|
    (heq_whiskerR_comp₂ B (H.map₂ α) (θ.comp a) (η.comp a))
  nat₃ {a b f f' α α'} Φ :=
    (heq_comp_whiskerL₃ B (θ.comp b) (η.comp b) (F.map₃ Φ)).trans <|
    (gray_whiskerL₃_heq rfl (η.nat₁ f) (η.nat₁ f') (η.nat₂ α) (η.nat₂ α') (η.nat₃ Φ)).trans <|
    (heq_whisker_mid₃ B (θ.comp b) (G.map₃ Φ) (η.comp a)).symm.trans <|
    (gray_whiskerR₃_heq (θ.nat₁ f) (θ.nat₁ f') (θ.nat₂ α) (θ.nat₂ α') (θ.nat₃ Φ) rfl).trans <|
    (heq_whiskerR_comp₃ B (H.map₃ Φ) (θ.comp a) (η.comp a))

end StrictGrayTrans

/-- **2-Cells of `GrayHom A B` (`GrayMod η θ`):**
Σ-natural modifications between parallel Gray-natural transformations `η, θ : F → G`.
On every 2-cell `α : f ⇒ f'` in `A`, `sigma_nat₂` enforces compatibility with the
Gray interchanger `Σ^B`: `B.inter (comp b) (F.map₂ α) ≍ B.interInv (G.map₂ α) (comp a)`. -/
structure GrayMod {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    (η θ : StrictGrayTrans F G) where
  comp : (a : A.Obj) → B.Hom₂ (η.comp a) (θ.comp a)
  nat₁ : ∀ {a b : A.Obj} (f : A.Hom₁ a b),
    HEq (B.whiskerR₂ (comp b) (F.map₁ f)) (B.whiskerL₂ (G.map₁ f) (comp a))
  sigma_nat₂ : ∀ {a b : A.Obj} {f f' : A.Hom₁ a b} (α : A.Hom₂ f f'),
    HEq (B.inter (comp b) (F.map₂ α)) (B.interInv (G.map₂ α) (comp a))

namespace GrayMod

theorem ext {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} {μ ν : GrayMod η θ}
    (h : ∀ a, μ.comp a = ν.comp a) : μ = ν := by
  cases μ; cases ν; simp only at h
  have hc : _ = _ := funext h
  subst hc; rfl

/-- Identity 2-cell modification `id₂ η : η ⇒ η`. -/
def id {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    (η : StrictGrayTrans F G) : GrayMod η η where
  comp a := (B.hom _ _).id₁ (η.comp a)
  nat₁ {a b} f := by
    rw [B.whiskerR₂_id, B.whiskerL₂_id]
    exact s2_id₁_heq (η.nat₁ f)
  sigma_nat₂ {a b f f'} α :=
    (heq_inter_id_left B (η.comp b) (F.map₂ α)).trans <|
    (s2_id₂_heq (η.nat₁ f) (η.nat₁ f') (η.nat₂ α)).trans <|
    (heq_interInv_id_right B (G.map₂ α) (η.comp a)).symm

/-- Vertical composition of Σ-natural modifications `ν •₂ μ : η₁ ⇒ η₃`
(preserving `sigma_nat₂` via Gray axioms G5 and G6⁻¹!). -/
def vcomp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η₁ η₂ η₃ : StrictGrayTrans F G}
    (ν : GrayMod η₂ η₃) (μ : GrayMod η₁ η₂) : GrayMod η₁ η₃ where
  comp a := (B.hom _ _).comp₁ (ν.comp a) (μ.comp a)
  nat₁ {a b} f := by
    rw [B.whiskerR₂_comp, B.whiskerL₂_comp]
    exact gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₃.nat₁ f) (ν.nat₁ f) (μ.nat₁ f)
  sigma_nat₂ {a b f f'} α := by
    rw [B.inter_comp_left (ν.comp b) (μ.comp b) (F.map₂ α),
        interInv_comp_right B (G.map₂ α) (ν.comp a) (μ.comp a)]
    have hL : HEq ((B.hom _ _).whiskerL (B.whiskerR₂ (ν.comp b) (F.map₁ f')) (B.inter (μ.comp b) (F.map₂ α)))
                  ((B.hom _ _).whiskerL (B.whiskerL₂ (G.map₁ f') (ν.comp a)) (B.interInv (G.map₂ α) (μ.comp a))) :=
      s2_whiskerL_heq (η₁.nat₁ f) (η₂.nat₁ f') (η₃.nat₁ f') (ν.nat₁ f')
        (gray_vcomp₂_heq (η₁.nat₁ f) (η₁.nat₁ f') (η₂.nat₁ f') (μ.nat₁ f') (η₁.nat₂ α))
        (gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₂.nat₁ f') (η₂.nat₂ α) (μ.nat₁ f))
        (μ.sigma_nat₂ α)
    have hR : HEq ((B.hom _ _).whiskerR (B.inter (ν.comp b) (F.map₂ α)) (B.whiskerR₂ (μ.comp b) (F.map₁ f)))
                  ((B.hom _ _).whiskerR (B.interInv (G.map₂ α) (ν.comp a)) (B.whiskerL₂ (G.map₁ f) (μ.comp a))) :=
      s2_whiskerR_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₃.nat₁ f')
        (gray_vcomp₂_heq (η₂.nat₁ f) (η₂.nat₁ f') (η₃.nat₁ f') (ν.nat₁ f') (η₂.nat₂ α))
        (gray_vcomp₂_heq (η₂.nat₁ f) (η₃.nat₁ f) (η₃.nat₁ f') (η₃.nat₂ α) (ν.nat₁ f))
        (ν.sigma_nat₂ α) (μ.nat₁ f)
    have hb : HEq ((B.hom _ _).comp₁ (B.whiskerR₂ (ν.comp b) (F.map₁ f')) (B.interSrc (μ.comp b) (F.map₂ α)))
                  ((B.hom _ _).comp₁ (B.whiskerL₂ (G.map₁ f') (ν.comp a)) (B.interTgt (G.map₂ α) (μ.comp a))) :=
      gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f') (η₃.nat₁ f') (ν.nat₁ f')
        (gray_vcomp₂_heq (η₁.nat₁ f) (η₁.nat₁ f') (η₂.nat₁ f') (μ.nat₁ f') (η₁.nat₂ α))
    have hc : HEq ((B.hom _ _).comp₁ (B.whiskerR₂ (ν.comp b) (F.map₁ f')) (B.interTgt (μ.comp b) (F.map₂ α)))
                  ((B.hom _ _).comp₁ (B.whiskerL₂ (G.map₁ f') (ν.comp a)) (B.interSrc (G.map₂ α) (μ.comp a))) :=
      gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f') (η₃.nat₁ f') (ν.nat₁ f')
        (gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₂.nat₁ f') (η₂.nat₂ α) (μ.nat₁ f))
    have he : HEq ((B.hom _ _).comp₁ (B.interTgt (ν.comp b) (F.map₂ α)) (B.whiskerR₂ (μ.comp b) (F.map₁ f)))
                  ((B.hom _ _).comp₁ (B.interSrc (G.map₂ α) (ν.comp a)) (B.whiskerL₂ (G.map₁ f) (μ.comp a))) :=
      gray_vcomp₂_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₃.nat₁ f')
        (gray_vcomp₂_heq (η₂.nat₁ f) (η₃.nat₁ f) (η₃.nat₁ f') (η₃.nat₂ α) (ν.nat₁ f))
        (μ.nat₁ f)
    exact heq_vcomp_paste (η₁.nat₁ f) (η₃.nat₁ f') _ _ _ _ _ _ hb hc he hL hR

/-- Left whiskering of a Σ-natural modification by a Gray-natural transformation `κ ◁₂ μ`
(preserving `sigma_nat₂` via Gray axioms G7 and G9!). -/
def whiskerL {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    (κ : StrictGrayTrans G H) {η θ : StrictGrayTrans F G}
    (μ : GrayMod η θ) : GrayMod (StrictGrayTrans.compTrans κ η) (StrictGrayTrans.compTrans κ θ) where
  comp a := B.whiskerL₂ (κ.comp a) (μ.comp a)
  nat₁ {a b} f :=
    (heq_whisker_mid₂ B (κ.comp b) (μ.comp b) (F.map₁ f)).trans <|
    (gray_whiskerL₂_heq rfl (η.nat₁ f) (θ.nat₁ f) (μ.nat₁ f)).trans <|
    (heq_comp_whiskerL₂ B (κ.comp b) (G.map₁ f) (μ.comp a)).symm.trans <|
    (gray_whiskerL₂_heq (κ.nat₁ f) rfl rfl HEq.rfl).trans <|
    (heq_comp_whiskerL₂ B (H.map₁ f) (κ.comp a) (μ.comp a))
  sigma_nat₂ {a b f f'} α :=
    (heq_inter_whiskerL B (κ.comp b) (μ.comp b) (F.map₂ α)).trans <|
    (gray_whiskerL₃_heq rfl (η.nat₁ f) (θ.nat₁ f')
      (gray_vcomp₂_heq (η.nat₁ f) (η.nat₁ f') (θ.nat₁ f') (μ.nat₁ f') (η.nat₂ α))
      (gray_vcomp₂_heq (η.nat₁ f) (θ.nat₁ f) (θ.nat₁ f') (θ.nat₂ α) (μ.nat₁ f))
      (μ.sigma_nat₂ α)).trans <|
    (heq_interInv_whiskerL B (κ.comp b) (G.map₂ α) (μ.comp a)).symm.trans <|
    (gray_interInv_heq (κ.nat₁ f) (κ.nat₁ f') rfl rfl (κ.nat₂ α) HEq.rfl).trans <|
    (heq_interInv_whiskerMid B (H.map₂ α) (κ.comp a) (μ.comp a))

/-- Right whiskering of a Σ-natural modification by a Gray-natural transformation `ν ▷₂ η`
(preserving `sigma_nat₂` via Gray axioms G8 and G9!). -/
def whiskerR {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    {κ₁ κ₂ : StrictGrayTrans G H} (ν : GrayMod κ₁ κ₂)
    (η : StrictGrayTrans F G) : GrayMod (StrictGrayTrans.compTrans κ₁ η) (StrictGrayTrans.compTrans κ₂ η) where
  comp a := B.whiskerR₂ (ν.comp a) (η.comp a)
  nat₁ {a b} f :=
    (heq_whiskerR_comp₂ B (ν.comp b) (η.comp b) (F.map₁ f)).trans <|
    (gray_whiskerR₂_heq rfl rfl HEq.rfl (η.nat₁ f)).trans <|
    (heq_whiskerR_comp₂ B (ν.comp b) (G.map₁ f) (η.comp a)).symm.trans <|
    (gray_whiskerR₂_heq (κ₁.nat₁ f) (κ₂.nat₁ f) (ν.nat₁ f) rfl).trans <|
    (heq_whisker_mid₂ B (H.map₁ f) (ν.comp a) (η.comp a))
  sigma_nat₂ {a b f f'} α :=
    (heq_inter_whiskerMid B (ν.comp b) (η.comp b) (F.map₂ α)).trans <|
    (gray_inter_heq rfl rfl (η.nat₁ f) (η.nat₁ f') HEq.rfl (η.nat₂ α)).trans <|
    (heq_inter_whiskerR B (ν.comp b) (G.map₂ α) (η.comp a)).symm.trans <|
    (gray_whiskerR₃_heq (κ₁.nat₁ f) (κ₂.nat₁ f')
      (gray_vcomp₂_heq (κ₁.nat₁ f) (κ₁.nat₁ f') (κ₂.nat₁ f') (ν.nat₁ f') (κ₁.nat₂ α))
      (gray_vcomp₂_heq (κ₁.nat₁ f) (κ₂.nat₁ f) (κ₂.nat₁ f') (κ₂.nat₂ α) (ν.nat₁ f))
      (ν.sigma_nat₂ α) rfl).trans <|
    (heq_interInv_whiskerR B (H.map₂ α) (ν.comp a) (η.comp a))

end GrayMod

/-- **3-Cells of `GrayHom A B` (`GrayPert μ μ'`):**
Natural 3-cell perturbations between parallel Σ-natural modifications `μ, μ' : η ⇒ θ`. -/
structure GrayPert {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} (μ μ' : GrayMod η θ) where
  comp : (a : A.Obj) → B.Hom₃ (μ.comp a) (μ'.comp a)
  nat₁ : ∀ {a b : A.Obj} (f : A.Hom₁ a b),
    HEq (B.whiskerR₃ (comp b) (F.map₁ f)) (B.whiskerL₃ (G.map₁ f) (comp a))

namespace GrayPert

theorem ext {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} {μ μ' : GrayMod η θ}
    {Φ Ψ : GrayPert μ μ'} (h : ∀ a, Φ.comp a = Ψ.comp a) : Φ = Ψ := by
  cases Φ; cases Ψ; simp only at h
  have hc : _ = _ := funext h
  subst hc; rfl

/-- Identity perturbation `id₃ μ : μ ⇛ μ`. -/
def id {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} (μ : GrayMod η θ) : GrayPert μ μ where
  comp a := (B.hom _ _).id₂ (μ.comp a)
  nat₁ {a b} f := by
    rw [B.whiskerR₃_id, B.whiskerL₃_id]
    exact s2_id₂_heq (η.nat₁ f) (θ.nat₁ f) (μ.nat₁ f)

/-- Vertical composition of perturbations `Ψ •₃ Φ`. -/
def vcomp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} {μ₁ μ₂ μ₃ : GrayMod η θ}
    (Ψ : GrayPert μ₂ μ₃) (Φ : GrayPert μ₁ μ₂) : GrayPert μ₁ μ₃ where
  comp a := (B.hom _ _).vcomp (Ψ.comp a) (Φ.comp a)
  nat₁ {a b} f := by
    rw [B.whiskerR₃_vcomp, B.whiskerL₃_vcomp]
    exact s2_vcomp_heq (η.nat₁ f) (θ.nat₁ f) (μ₁.nat₁ f) (μ₂.nat₁ f) (μ₃.nat₁ f) (Ψ.nat₁ f) (Φ.nat₁ f)

/-- Horizontal composition of perturbations inside hom 2-categories. -/
def hcomp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η₁ η₂ η₃ : StrictGrayTrans F G}
    {ν₁ ν₂ : GrayMod η₂ η₃} {μ₁ μ₂ : GrayMod η₁ η₂}
    (Ψ : GrayPert ν₁ ν₂) (Φ : GrayPert μ₁ μ₂) :
    GrayPert (GrayMod.vcomp ν₁ μ₁) (GrayMod.vcomp ν₂ μ₂) where
  comp a := (B.hom _ _).hcomp (Ψ.comp a) (Φ.comp a)
  nat₁ {a b} f :=
    (heq_whiskerR₃_hcomp B (Ψ.comp b) (Φ.comp b) (F.map₁ f)).trans <|
    (s2_hcomp_heq (η₁.nat₁ f) (η₂.nat₁ f) (η₃.nat₁ f)
      (ν₁.nat₁ f) (ν₂.nat₁ f) (μ₁.nat₁ f) (μ₂.nat₁ f) (Ψ.nat₁ f) (Φ.nat₁ f)).trans <|
    (heq_whiskerL₃_hcomp B (G.map₁ f) (Ψ.comp a) (Φ.comp a)).symm

/-- Outer left whiskering of a perturbation `κ ◁₃ Φ`. -/
def whiskerL {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    (κ : StrictGrayTrans G H) {η θ : StrictGrayTrans F G}
    {μ μ' : GrayMod η θ} (Φ : GrayPert μ μ') :
    GrayPert (GrayMod.whiskerL κ μ) (GrayMod.whiskerL κ μ') where
  comp a := B.whiskerL₃ (κ.comp a) (Φ.comp a)
  nat₁ {a b} f :=
    (heq_whisker_mid₃ B (κ.comp b) (Φ.comp b) (F.map₁ f)).trans <|
    (gray_whiskerL₃_heq rfl (η.nat₁ f) (θ.nat₁ f) (μ.nat₁ f) (μ'.nat₁ f) (Φ.nat₁ f)).trans <|
    (heq_comp_whiskerL₃ B (κ.comp b) (G.map₁ f) (Φ.comp a)).symm.trans <|
    (gray_whiskerL₃_heq (κ.nat₁ f) rfl rfl HEq.rfl HEq.rfl HEq.rfl).trans <|
    (heq_comp_whiskerL₃ B (H.map₁ f) (κ.comp a) (Φ.comp a))

/-- Outer right whiskering of a perturbation `Ψ ▷₃ η`. -/
def whiskerR {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    {κ₁ κ₂ : StrictGrayTrans G H} {ν ν' : GrayMod κ₁ κ₂}
    (Ψ : GrayPert ν ν') (η : StrictGrayTrans F G) :
    GrayPert (GrayMod.whiskerR ν η) (GrayMod.whiskerR ν' η) where
  comp a := B.whiskerR₃ (Ψ.comp a) (η.comp a)
  nat₁ {a b} f :=
    (heq_whiskerR_comp₃ B (Ψ.comp b) (η.comp b) (F.map₁ f)).trans <|
    (gray_whiskerR₃_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (η.nat₁ f)).trans <|
    (heq_whiskerR_comp₃ B (Ψ.comp b) (G.map₁ f) (η.comp a)).symm.trans <|
    (gray_whiskerR₃_heq (κ₁.nat₁ f) (κ₂.nat₁ f) (ν.nat₁ f) (ν'.nat₁ f) (Ψ.nat₁ f) rfl).trans <|
    (heq_whisker_mid₃ B (H.map₁ f) (Ψ.comp a) (η.comp a))

/-- Pointwise Gray interchanger `Σ^{[A,B]}_{ν, μ}` as a valid perturbation
(naturality proved via the 3-step Gray-axiom bridge G8 → G9 → G7!). -/
def inter {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    {κ₁ κ₂ : StrictGrayTrans G H} {η₁ η₂ : StrictGrayTrans F G}
    (ν : GrayMod κ₁ κ₂) (μ : GrayMod η₁ η₂) :
    GrayPert (GrayMod.vcomp (GrayMod.whiskerR ν η₂) (GrayMod.whiskerL κ₁ μ))
             (GrayMod.vcomp (GrayMod.whiskerL κ₂ μ) (GrayMod.whiskerR ν η₁)) where
  comp a := B.inter (ν.comp a) (μ.comp a)
  nat₁ {a b} f :=
    (heq_inter_whiskerR B (ν.comp b) (μ.comp b) (F.map₁ f)).trans <|
    (gray_inter_heq rfl rfl (η₁.nat₁ f) (η₂.nat₁ f) HEq.rfl (μ.nat₁ f)).trans <|
    (heq_inter_whiskerMid B (ν.comp b) (G.map₁ f) (μ.comp a)).symm.trans <|
    (gray_inter_heq (κ₁.nat₁ f) (κ₂.nat₁ f) rfl rfl (ν.nat₁ f) HEq.rfl).trans <|
    (heq_inter_whiskerL B (H.map₁ f) (ν.comp a) (μ.comp a))

/-- Pointwise inverse Gray interchanger `(Σ^{[A,B]}_{ν, μ})⁻¹` as a valid perturbation. -/
def interInv {A B : GrayCategory} {F G H : StrictGrayFunctor A B}
    {κ₁ κ₂ : StrictGrayTrans G H} {η₁ η₂ : StrictGrayTrans F G}
    (ν : GrayMod κ₁ κ₂) (μ : GrayMod η₁ η₂) :
    GrayPert (GrayMod.vcomp (GrayMod.whiskerL κ₂ μ) (GrayMod.whiskerR ν η₁))
             (GrayMod.vcomp (GrayMod.whiskerR ν η₂) (GrayMod.whiskerL κ₁ μ)) where
  comp a := B.interInv (ν.comp a) (μ.comp a)
  nat₁ {a b} f :=
    (heq_interInv_whiskerR B (ν.comp b) (μ.comp b) (F.map₁ f)).trans <|
    (gray_interInv_heq rfl rfl (η₁.nat₁ f) (η₂.nat₁ f) HEq.rfl (μ.nat₁ f)).trans <|
    (heq_interInv_whiskerMid B (ν.comp b) (G.map₁ f) (μ.comp a)).symm.trans <|
    (gray_interInv_heq (κ₁.nat₁ f) (κ₂.nat₁ f) rfl rfl (ν.nat₁ f) HEq.rfl).trans <|
    (heq_interInv_whiskerL B (H.map₁ f) (ν.comp a) (μ.comp a))

end GrayPert

/-! ## 3. Full `GrayCategory` Structure on `GrayHom A B` -/

namespace GrayHom

/-- Hom strict 2-category core of `GrayHom A B` between `F` and `G`. -/
abbrev homCore {A B : GrayCategory} (F G : StrictGrayFunctor A B) : Strict2CatCore where
  Obj := StrictGrayTrans F G
  Hom η θ := GrayMod η θ
  Hom2 μ μ' := GrayPert μ μ'
  id₁ η := GrayMod.id η
  comp₁ ν μ := GrayMod.vcomp ν μ
  id_comp₁ μ := GrayMod.ext fun a => (B.hom _ _).id_comp₁ (μ.comp a)
  comp₁_id μ := GrayMod.ext fun a => (B.hom _ _).comp₁_id (μ.comp a)
  assoc₁ ξ ν μ := GrayMod.ext fun a => (B.hom _ _).assoc₁ (ξ.comp a) (ν.comp a) (μ.comp a)
  id₂ μ := GrayPert.id μ
  vcomp Ψ Φ := GrayPert.vcomp Ψ Φ
  id_vcomp Φ := GrayPert.ext fun a => (B.hom _ _).id_vcomp (Φ.comp a)
  vcomp_id Φ := GrayPert.ext fun a => (B.hom _ _).vcomp_id (Φ.comp a)
  vcomp_assoc Θ Ψ Φ := GrayPert.ext fun a => (B.hom _ _).vcomp_assoc (Θ.comp a) (Ψ.comp a) (Φ.comp a)
  hcomp Ψ Φ := GrayPert.hcomp Ψ Φ
  hcomp_id ν μ := GrayPert.ext fun a => (B.hom _ _).hcomp_id (ν.comp a) (μ.comp a)
  interchange Ψ₂ Ψ₁ Φ₂ Φ₁ := GrayPert.ext fun a =>
    (B.hom _ _).interchange (Ψ₂.comp a) (Ψ₁.comp a) (Φ₂.comp a) (Φ₁.comp a)

private theorem homCore_eqToHom₁_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} (h : η = θ) (a : A.Obj) :
    ((homCore F G).eqToHom₁ h).comp a = (B.hom _ _).eqToHom₁ (congrArg (fun u => u.comp a) h) := by
  cases h; rfl

private theorem homCore_eqToHom₂_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} {μ ν : GrayMod η θ} (h : μ = ν) (a : A.Obj) :
    ((homCore F G).eqToHom₂ h).comp a = (B.hom _ _).eqToHom₂ (congrArg (fun u => u.comp a) h) := by
  cases h; rfl

/-- Hom strict 2-category of `GrayHom A B`. -/
abbrev hom {A B : GrayCategory} (F G : StrictGrayFunctor A B) : Strict2Cat where
  toStrict2CatCore := homCore F G
  id_hcomp Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp (((homCore F G).eqToHom₂ _).comp a) _ =
           (B.hom _ _).vcomp _ (((homCore F G).eqToHom₂ _).comp a)
    rw [homCore_eqToHom₂_comp, homCore_eqToHom₂_comp]
    exact (B.hom _ _).id_hcomp (Φ.comp a)
  hcomp_id_right Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp (((homCore F G).eqToHom₂ _).comp a) _ =
           (B.hom _ _).vcomp _ (((homCore F G).eqToHom₂ _).comp a)
    rw [homCore_eqToHom₂_comp, homCore_eqToHom₂_comp]
    exact (B.hom _ _).hcomp_id_right (Φ.comp a)
  hcomp_assoc Θ Ψ Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp (((homCore F G).eqToHom₂ _).comp a) _ =
           (B.hom _ _).vcomp _ (((homCore F G).eqToHom₂ _).comp a)
    rw [homCore_eqToHom₂_comp, homCore_eqToHom₂_comp]
    exact (B.hom _ _).hcomp_assoc (Θ.comp a) (Ψ.comp a) (Φ.comp a)

private theorem hom_eqToHom₁_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} (h : η = θ) (a : A.Obj) :
    ((hom F G).eqToHom₁ h).comp a = (B.hom _ _).eqToHom₁ (congrArg (fun u => u.comp a) h) := by
  cases h; rfl

private theorem hom_eqToHom₂_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η θ : StrictGrayTrans F G} {μ ν : GrayMod η θ} (h : μ = ν) (a : A.Obj) :
    ((hom F G).eqToHom₂ h).comp a = (B.hom _ _).eqToHom₂ (congrArg (fun u => u.comp a) h) := by
  cases h; rfl

private theorem hom_whiskerL_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η₁ η₂ η₃ : StrictGrayTrans F G}
    (ν : GrayMod η₂ η₃) {μ₁ μ₂ : GrayMod η₁ η₂} (Φ : GrayPert μ₁ μ₂) (a : A.Obj) :
    ((hom F G).whiskerL ν Φ).comp a = (B.hom _ _).whiskerL (ν.comp a) (Φ.comp a) := rfl

private theorem hom_whiskerR_comp {A B : GrayCategory} {F G : StrictGrayFunctor A B}
    {η₁ η₂ η₃ : StrictGrayTrans F G}
    {ν₁ ν₂ : GrayMod η₂ η₃} (Ψ : GrayPert ν₁ ν₂) (μ : GrayMod η₁ η₂) (a : A.Obj) :
    ((hom F G).whiskerR Ψ μ).comp a = (B.hom _ _).whiskerR (Ψ.comp a) (μ.comp a) := rfl

/-- Underlying `GrayCore` of the strict-1-cell internal hom `GrayHom A B`. -/
abbrev core (A B : GrayCategory) : GrayCore where
  Obj := StrictGrayFunctor A B
  hom F G := hom F G
  id₁ F := StrictGrayTrans.id F
  comp₁ θ η := StrictGrayTrans.compTrans θ η
  id_comp₁ η := StrictGrayTrans.ext fun a => B.id_comp₁ (η.comp a)
  comp₁_id η := StrictGrayTrans.ext fun a => B.comp₁_id (η.comp a)
  assoc₁ κ θ η := StrictGrayTrans.ext fun a => B.assoc₁ (κ.comp a) (θ.comp a) (η.comp a)
  whiskerL₂ {_ _ _} κ {_ _} μ := GrayMod.whiskerL κ μ
  whiskerR₂ ν η := GrayMod.whiskerR ν η
  whiskerL₃ {_ _ _} κ {_ _ _ _} Φ := GrayPert.whiskerL κ Φ
  whiskerR₃ Ψ η := GrayPert.whiskerR Ψ η
  whiskerL₂_id κ η := GrayMod.ext fun a => B.whiskerL₂_id (κ.comp a) (η.comp a)
  whiskerL₂_comp {_ _ _} κ {_ _ _} μ₂ μ₁ := GrayMod.ext fun a => B.whiskerL₂_comp (κ.comp a) (μ₂.comp a) (μ₁.comp a)
  whiskerL₃_id {_ _ _} κ {_ _} μ := GrayPert.ext fun a => B.whiskerL₃_id (κ.comp a) (μ.comp a)
  whiskerL₃_vcomp {_ _ _} κ {_ _ _ _ _} Φ₂ Φ₁ := GrayPert.ext fun a => B.whiskerL₃_vcomp (κ.comp a) (Φ₂.comp a) (Φ₁.comp a)
  whiskerL₃_hcomp {_ _ _} κ {_ _ _ _ _ _ _} Ψ Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_eqToHom₂_comp]; exact B.whiskerL₃_hcomp (κ.comp a) (Ψ.comp a) (Φ.comp a)
  whiskerR₂_id κ η := GrayMod.ext fun a => B.whiskerR₂_id (κ.comp a) (η.comp a)
  whiskerR₂_comp ν₂ ν₁ η := GrayMod.ext fun a => B.whiskerR₂_comp (ν₂.comp a) (ν₁.comp a) (η.comp a)
  whiskerR₃_id ν η := GrayPert.ext fun a => B.whiskerR₃_id (ν.comp a) (η.comp a)
  whiskerR₃_vcomp Ψ₂ Ψ₁ η := GrayPert.ext fun a => B.whiskerR₃_vcomp (Ψ₂.comp a) (Ψ₁.comp a) (η.comp a)
  whiskerR₃_hcomp Ψ Φ η := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_eqToHom₂_comp]; exact B.whiskerR₃_hcomp (Ψ.comp a) (Φ.comp a) (η.comp a)
  id_whiskerL₂ μ := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [hom_eqToHom₁_comp]; exact B.id_whiskerL₂ (μ.comp a)
  whiskerR_id₂ ν := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [hom_eqToHom₁_comp]; exact B.whiskerR_id₂ (ν.comp a)
  comp_whiskerL₂ {_ _ _ _} κ θ {_ _} μ := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [hom_eqToHom₁_comp]; exact B.comp_whiskerL₂ (κ.comp a) (θ.comp a) (μ.comp a)
  whiskerR_comp₂ ξ θ η := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [hom_eqToHom₁_comp]; exact B.whiskerR_comp₂ (ξ.comp a) (θ.comp a) (η.comp a)
  whisker_mid₂ {_ _ _ _} κ {_ _} ν η := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [hom_eqToHom₁_comp]; exact B.whisker_mid₂ (κ.comp a) (ν.comp a) (η.comp a)
  id_whiskerL₃ Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact hom_eqToHom₁_comp _ a
    · exact hom_eqToHom₁_comp _ a
    · exact B.id_whiskerL₃ (Φ.comp a)
  whiskerR_id₃ Ψ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact hom_eqToHom₁_comp _ a
    · exact hom_eqToHom₁_comp _ a
    · exact B.whiskerR_id₃ (Ψ.comp a)
  comp_whiskerL₃ {_ _ _ _} κ θ {_ _ _ _} Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact hom_eqToHom₁_comp _ a
    · exact hom_eqToHom₁_comp _ a
    · exact B.comp_whiskerL₃ (κ.comp a) (θ.comp a) (Φ.comp a)
  whiskerR_comp₃ Θ θ η := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact hom_eqToHom₁_comp _ a
    · exact hom_eqToHom₁_comp _ a
    · exact B.whiskerR_comp₃ (Θ.comp a) (θ.comp a) (η.comp a)
  whisker_mid₃ {_ _ _ _} κ {_ _ _ _} Ψ η := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact hom_eqToHom₁_comp _ a
    · exact hom_eqToHom₁_comp _ a
    · exact B.whisker_mid₃ (κ.comp a) (Ψ.comp a) (η.comp a)

private theorem core_eqToHom₂_comp {A B : GrayCategory}
    {F G : (core A B).Obj} {η θ : (core A B).Hom₁ F G} (h : η = θ) (a : A.Obj) :
    ((core A B).eqToHom₂ h).comp a = B.eqToHom₂ (congrArg (fun u => u.comp a) h) := by
  cases h; rfl

end GrayHom

/-- **Strict-1-Cell / Σ-Natural-2-Cell Internal Function Space `GrayHom A B`:**
For any two Gray-categories `A` and `B`, `GrayHom A B` is a genuine `GrayCategory`
whose 0-cells are strict Gray-functors, 1-cells are strict Gray-natural transformations,
2-cells are Σ-natural modifications, and 3-cells are natural perturbations, with
pointwise Gray interchanger `Σ^{[A,B]}_{ν, μ}(a) = Σ^B_{ν_a, μ_a}` satisfying all
nine Gray-category axioms **(G1)–(G9)**. -/
abbrev GrayHom (A B : GrayCategory) : GrayCategory where
  toGrayCore := GrayHom.core A B
  inter ν μ := GrayPert.inter ν μ
  interInv ν μ := GrayPert.interInv ν μ
  inter_inv_comp ν μ := GrayPert.ext fun a => B.inter_inv_comp (ν.comp a) (μ.comp a)
  inter_comp_inv ν μ := GrayPert.ext fun a => B.inter_comp_inv (ν.comp a) (μ.comp a)
  inter_natural Ψ Φ := GrayPert.ext fun a => B.inter_natural (Ψ.comp a) (Φ.comp a)
  inter_id_left {_ _ _} κ {_ _} μ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = _
    simp only [GrayHom.hom_eqToHom₂_comp]; exact B.inter_id_left (κ.comp a) (μ.comp a)
  inter_id_right ν η := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = _
    simp only [GrayHom.hom_eqToHom₂_comp]; exact B.inter_id_right (ν.comp a) (η.comp a)
  inter_comp_left ν₂ ν₁ μ := GrayPert.ext fun a => by
    change B.inter _ _ = (B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ _)))
    simp only [GrayHom.hom_whiskerL_comp, GrayHom.hom_whiskerR_comp, GrayHom.hom_eqToHom₂_comp]
    exact B.inter_comp_left (ν₂.comp a) (ν₁.comp a) (μ.comp a)
  inter_comp_right ν μ₂ μ₁ := GrayPert.ext fun a => by
    change B.inter _ _ = (B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ ((B.hom _ _).vcomp _ _)))
    simp only [GrayHom.hom_whiskerL_comp, GrayHom.hom_whiskerR_comp, GrayHom.hom_eqToHom₂_comp]
    exact B.inter_comp_right (ν.comp a) (μ₂.comp a) (μ₁.comp a)
  inter_whiskerL {_ _ _ _} κ {_ _ _ _} ν μ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [GrayHom.hom_whiskerL_comp, GrayHom.hom_whiskerR_comp, GrayHom.hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact B.inter_whiskerL (κ.comp a) (ν.comp a) (μ.comp a)
  inter_whiskerR ν μ η := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [GrayHom.hom_whiskerL_comp, GrayHom.hom_whiskerR_comp, GrayHom.hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact B.inter_whiskerR (ν.comp a) (μ.comp a) (η.comp a)
  inter_whiskerMid {_ _ _ _ _ _} ξ κ {_ _} μ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [GrayHom.hom_whiskerL_comp, GrayHom.hom_whiskerR_comp, GrayHom.hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact GrayHom.core_eqToHom₂_comp _ a
    · exact B.inter_whiskerMid (ξ.comp a) (κ.comp a) (μ.comp a)

/-- **Theorem (`GrayHom A B` is a Full Weak GPS Tricategory):** -/
abbrev GrayHom.toGPSTricategory (A B : GrayCategory) : GPSTricategory :=
  (GrayHom A B).toGPSTricategory

/-! ## 4. Universal Operations on `GrayHom`: `evalPt`, `constFun`, `postComp`, `curry` -/

namespace GrayHom

/-- Helper: naturality square from `HEq` for any `Strict2Cat`. -/
private theorem eqToHom₂_conj_of_heq {K : Strict2Cat} {u v u' v' : K.Obj}
    (hu : u = u') (hv : v = v')
    {x₁ x₂ : K.Hom u v} {y₁ y₂ : K.Hom u' v'}
    {Φ : K.Hom2 x₁ x₂} {Ψ : K.Hom2 y₁ y₂}
    (h1 : K.comp₁ (K.eqToHom₁ hv) x₁ = K.comp₁ y₁ (K.eqToHom₁ hu))
    (h2 : K.comp₁ (K.eqToHom₁ hv) x₂ = K.comp₁ y₂ (K.eqToHom₁ hu))
    (hΦ : HEq Φ Ψ) :
    K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.eqToHom₁ hv) Φ) =
      K.vcomp (K.whiskerR Ψ (K.eqToHom₁ hu)) (K.eqToHom₂ h1) := by
  cases hu; cases hv
  have hx1 : x₁ = y₁ := by
    simpa only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁, K.id_comp₁, K.comp₁_id] using h1
  have hx2 : x₂ = y₂ := by
    simpa only [Strict2Cat.eqToHom₁, Strict2CatCore.eqToHom₁, K.id_comp₁, K.comp₁_id] using h2
  cases hx1; cases hx2; cases (eq_of_heq hΦ)
  unfold Strict2Cat.eqToHom₁ Strict2CatCore.eqToHom₁ at h1 h2 ⊢
  have h1' : K.eqToHom₂ h1 =
      K.vcomp (K.eqToHom₂ (K.comp₁_id x₁).symm) (K.eqToHom₂ (K.id_comp₁ x₁)) :=
    (K.toStrict2CatCore.eqToHom₂_trans (K.id_comp₁ x₁) (K.comp₁_id x₁).symm).symm
  have h2' : K.eqToHom₂ h2 =
      K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) (K.eqToHom₂ (K.id_comp₁ x₂)) :=
    (K.toStrict2CatCore.eqToHom₂_trans (K.id_comp₁ x₂) (K.comp₁_id x₂).symm).symm
  have hR_inv : K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) Φ =
      K.vcomp (K.whiskerR Φ (K.id₁ u)) (K.eqToHom₂ (K.comp₁_id x₁).symm) := by
    have hR : K.vcomp (K.eqToHom₂ (K.comp₁_id x₂)) (K.whiskerR Φ (K.id₁ u)) =
        K.vcomp Φ (K.eqToHom₂ (K.comp₁_id x₁)) := K.hcomp_id_right Φ
    calc K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) Φ
        = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) (K.vcomp Φ (K.id₂ x₁)) := by
            rw [K.vcomp_id]
      _ = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)
            (K.vcomp Φ (K.vcomp (K.eqToHom₂ (K.comp₁_id x₁)) (K.eqToHom₂ (K.comp₁_id x₁).symm))) := by
            rw [K.toStrict2CatCore.eqToHom₂_trans, Strict2CatCore.eqToHom₂_refl]
      _ = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)
            (K.vcomp (K.vcomp Φ (K.eqToHom₂ (K.comp₁_id x₁))) (K.eqToHom₂ (K.comp₁_id x₁).symm)) :=
            congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)) (K.vcomp_assoc Φ _ _).symm
      _ = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)
            (K.vcomp (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂)) (K.whiskerR Φ (K.id₁ u)))
              (K.eqToHom₂ (K.comp₁_id x₁).symm)) := by
            rw [← hR]
      _ = K.vcomp (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) (K.eqToHom₂ (K.comp₁_id x₂)))
            (K.vcomp (K.whiskerR Φ (K.id₁ u)) (K.eqToHom₂ (K.comp₁_id x₁).symm)) := by
            rw [K.vcomp_assoc, ← K.vcomp_assoc]
      _ = K.vcomp (K.whiskerR Φ (K.id₁ u)) (K.eqToHom₂ (K.comp₁_id x₁).symm) := by
            rw [K.toStrict2CatCore.eqToHom₂_trans, Strict2CatCore.eqToHom₂_refl, K.id_vcomp]
  have hL : K.vcomp (K.eqToHom₂ (K.id_comp₁ x₂)) (K.whiskerL (K.id₁ v) Φ) =
      K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ x₁)) := K.id_hcomp Φ
  calc K.vcomp (K.eqToHom₂ h2) (K.whiskerL (K.id₁ v) Φ)
      = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)
          (K.vcomp (K.eqToHom₂ (K.id_comp₁ x₂)) (K.whiskerL (K.id₁ v) Φ)) := by
          rw [h2', K.vcomp_assoc]
    _ = K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm)
          (K.vcomp Φ (K.eqToHom₂ (K.id_comp₁ x₁))) := by
          rw [hL]
    _ = K.vcomp (K.vcomp (K.eqToHom₂ (K.comp₁_id x₂).symm) Φ)
          (K.eqToHom₂ (K.id_comp₁ x₁)) := by
          rw [← K.vcomp_assoc]
    _ = K.vcomp (K.vcomp (K.whiskerR Φ (K.id₁ u)) (K.eqToHom₂ (K.comp₁_id x₁).symm))
          (K.eqToHom₂ (K.id_comp₁ x₁)) := by
          rw [hR_inv]
    _ = K.vcomp (K.whiskerR Φ (K.id₁ u)) (K.eqToHom₂ h1) := by
          rw [K.vcomp_assoc, ← h1']

/-- Constant strict Gray-functor `A → B` valued at a fixed 0-cell `b₀ : B.Obj`. -/
abbrev constObjFunctor (A B : GrayCategory) (b₀ : B.Obj) : StrictGrayFunctor A B where
  map₀ _ := b₀
  map₁ _ := B.id₁ b₀
  map₂ _ := (B.hom b₀ b₀).id₁ (B.id₁ b₀)
  map₃ _ := (B.hom b₀ b₀).id₂ ((B.hom b₀ b₀).id₁ (B.id₁ b₀))
  map_id₁ _ := rfl
  map_comp₁ _ _ := (B.id_comp₁ (B.id₁ b₀)).symm
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := ((B.hom b₀ b₀).id_comp₁ _).symm
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := ((B.hom b₀ b₀).id_vcomp _).symm
  map_whiskerL₂ {_ _ _} _ {_ _} _ := by
    rw [B.whiskerL₂_id, (B.hom b₀ b₀).comp₁_id, (B.hom b₀ b₀).id_comp₁]
  map_whiskerR₂ {_ _ _ _ _} _ _ := by
    rw [B.whiskerR₂_id, (B.hom b₀ b₀).comp₁_id, (B.hom b₀ b₀).id_comp₁]
  map_inter _ _ hsrc htgt := by
    have hEq : HEq (B.inter ((B.hom b₀ b₀).id₁ (B.id₁ b₀)) ((B.hom b₀ b₀).id₁ (B.id₁ b₀)))
                   ((B.hom b₀ b₀).id₂ ((B.hom b₀ b₀).id₁ (B.id₁ b₀))) := by
      have hi := heq_inter_id_left B (B.id₁ b₀) ((B.hom b₀ b₀).id₁ (B.id₁ b₀))
      rw [B.whiskerL₂_id] at hi
      exact hi.trans (s2_id₂_heq (B.id_comp₁ (B.id₁ b₀)) (B.id_comp₁ (B.id₁ b₀))
        (s2_id₁_heq (B.id_comp₁ (B.id₁ b₀))))
    exact eqToHom₂_conj_of_heq (K := B.hom b₀ b₀)
      (B.id_comp₁ (B.id₁ b₀)).symm (B.id_comp₁ (B.id₁ b₀)).symm hsrc htgt hEq.symm
  map_hcomp₃ _ _ := by
    rw [(B.hom b₀ b₀).hcomp_id, (B.hom b₀ b₀).vcomp_id, (B.hom b₀ b₀).id_vcomp]
  map_whiskerL₃ {_ _ _} _ {_ _ _ _} _ := by
    rw [B.whiskerL₃_id]
    unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerR
    rw [(B.hom b₀ b₀).hcomp_id, (B.hom b₀ b₀).hcomp_id, (B.hom b₀ b₀).vcomp_id, (B.hom b₀ b₀).id_vcomp]
  map_whiskerR₃ {_ _ _ _ _ _ _} _ _ := by
    rw [B.whiskerR₃_id]
    unfold Strict2Cat.whiskerL Strict2CatCore.whiskerL Strict2Cat.whiskerR Strict2CatCore.whiskerR
    rw [(B.hom b₀ b₀).hcomp_id, (B.hom b₀ b₀).hcomp_id, (B.hom b₀ b₀).vcomp_id, (B.hom b₀ b₀).id_vcomp]

/-- **Evaluation Strict Gray-Functor `evalPt a : GrayHom A B → B`** at a 0-cell `a : A.Obj`. -/
def evalPt {A B : GrayCategory} (a : A.Obj) : StrictGrayFunctor (GrayHom A B) B where
  map₀ F := F.map₀ a
  map₁ η := η.comp a
  map₂ μ := μ.comp a
  map₃ Φ := Φ.comp a
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp₂ _ _ := rfl
  map_id₃ _ := rfl
  map_vcomp₃ _ _ := rfl
  map_whiskerL₂ {_ _ _} κ {_ _} μ :=
    ((B.hom _ _).id_comp₁ (B.whiskerL₂ (κ.comp a) (μ.comp a))).trans ((B.hom _ _).comp₁_id _).symm
  map_whiskerR₂ {_ _ _ _ _} ν η :=
    ((B.hom _ _).id_comp₁ (B.whiskerR₂ (ν.comp a) (η.comp a))).trans ((B.hom _ _).comp₁_id _).symm
  map_inter {_ _ _ _ _ _ _} _ _ hsrc htgt :=
    eqToHom₂_conj_of_heq (K := B.hom _ _) rfl rfl hsrc htgt HEq.rfl
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ :=
    ((B.hom _ _).id_vcomp ((B.hom _ _).hcomp (Ψ.comp a) (Φ.comp a))).trans ((B.hom _ _).vcomp_id _).symm
  map_whiskerL₃ {_ _ _} _ {_ _ _ _} _ :=
    eqToHom₂_conj_of_heq (K := B.hom _ _) rfl rfl _ _ HEq.rfl
  map_whiskerR₃ {_ _ _ _ _ _ _} _ _ :=
    eqToHom₂_conj_of_heq (K := B.hom _ _) rfl rfl _ _ HEq.rfl

/-- **Constant-Functor Embedding `constFun A B : B → GrayHom A B`:**
Embeds `B` into `GrayHom A B` by mapping every 0-, 1-, 2-, 3-cell of `B` to the
corresponding constant functor / transformation / Σ-natural modification / perturbation. -/
def constFun (A B : GrayCategory) : StrictGrayFunctor B (GrayHom A B) where
  map₀ b := constObjFunctor A B b
  map₁ {b₁ b₂} g :=
    { comp := fun _ => g
      nat₁ := fun _ => by rw [B.comp₁_id, B.id_comp₁]
      nat₂ := fun _ => by
        rw [B.whiskerL₂_id, B.whiskerR₂_id]
        exact s2_id₁_heq ((B.comp₁_id g).trans (B.id_comp₁ g).symm)
      nat₃ := fun _ => by
        rw [B.whiskerL₃_id, B.whiskerR₃_id, B.whiskerL₂_id, B.whiskerR₂_id]
        exact s2_id₂_heq ((B.comp₁_id g).trans (B.id_comp₁ g).symm)
          ((B.comp₁_id g).trans (B.id_comp₁ g).symm)
          (s2_id₁_heq ((B.comp₁_id g).trans (B.id_comp₁ g).symm)) }
  map₂ {b₁ b₂ g g'} β :=
    { comp := fun _ => β
      nat₁ := fun _ => (heq_whiskerR_id₂ B β).trans (heq_id_whiskerL₂ B β).symm
      sigma_nat₂ := fun _ =>
        (heq_inter_id_right B β (B.id₁ b₁)).trans <|
        (s2_id₂_heq ((B.comp₁_id g).trans (B.id_comp₁ g).symm)
          ((B.comp₁_id g').trans (B.id_comp₁ g').symm)
          ((heq_whiskerR_id₂ B β).trans (heq_id_whiskerL₂ B β).symm)).trans <|
        (heq_interInv_id_left B (B.id₁ b₂) β).symm }
  map₃ {b₁ b₂ g g' β β'} Ψ :=
    { comp := fun _ => Ψ
      nat₁ := fun _ => (heq_whiskerR_id₃ B Ψ).trans (heq_id_whiskerL₃ B Ψ).symm }
  map_id₁ _ := StrictGrayTrans.ext fun _ => rfl
  map_comp₁ _ _ := StrictGrayTrans.ext fun _ => rfl
  map_id₂ _ := GrayMod.ext fun _ => rfl
  map_vcomp₂ _ _ := GrayMod.ext fun _ => rfl
  map_id₃ _ := GrayPert.ext fun _ => rfl
  map_vcomp₃ _ _ := GrayPert.ext fun _ => rfl
  map_whiskerL₂ {_ _ _} g {_ _} α := GrayMod.ext fun _ => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    rw [core_eqToHom₂_comp, core_eqToHom₂_comp]
    exact ((B.hom _ _).id_comp₁ (B.whiskerL₂ g α)).trans ((B.hom _ _).comp₁_id _).symm
  map_whiskerR₂ {_ _ _ _ _} β f := GrayMod.ext fun _ => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    rw [core_eqToHom₂_comp, core_eqToHom₂_comp]
    exact ((B.hom _ _).id_comp₁ (B.whiskerR₂ β f)).trans ((B.hom _ _).comp₁_id _).symm
  map_inter {_ _ _ _ _ _ _} β α _ _ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.id B).map_inter β α
        ((StrictGrayFunctor.id B).toGrayFunctor.map_interSrc β α)
        ((StrictGrayFunctor.id B).toGrayFunctor.map_interTgt β α)
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ := GrayPert.ext fun _ => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_eqToHom₂_comp]
    exact (StrictGrayFunctor.id B).map_hcomp₃ Ψ Φ
  map_whiskerL₃ {_ _ _} g {_ _ _ _} Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.id B).map_whiskerL₃ g Φ
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ f := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.id B).map_whiskerR₃ Ψ f

/-- Evaluating `constFun A B` at any point `a : A.Obj` is strictly `id B`. -/
theorem evalPt_constFun {A B : GrayCategory} (a : A.Obj) :
    StrictGrayFunctor.comp (evalPt a) (constFun A B) = StrictGrayFunctor.id B :=
  StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Covariant Postcomposition `postComp P : GrayHom A B → GrayHom A C`:**
Maps `F ↦ P ∘ F`, `η ↦ P(η)`, `μ ↦ P(μ)`, `Φ ↦ P(Φ)`. -/
def postComp {A B C : GrayCategory} (P : StrictGrayFunctor B C) :
    StrictGrayFunctor (GrayHom A B) (GrayHom A C) where
  map₀ F := StrictGrayFunctor.comp P F
  map₁ {F G} η :=
    { comp := fun a => P.map₁ (η.comp a)
      nat₁ := fun {a b} f => by
        change C.comp₁ (P.map₁ (η.comp b)) (P.map₁ (F.map₁ f)) =
               C.comp₁ (P.map₁ (G.map₁ f)) (P.map₁ (η.comp a))
        rw [← P.map_comp₁, η.nat₁ f, P.map_comp₁]
      nat₂ := fun {a b f f'} α =>
        (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.map_whiskerL₂ (η.comp b) (F.map₂ α))).symm.trans <|
        (func_map₂_heq P (η.nat₁ f) (η.nat₁ f') (η.nat₂ α)).trans <|
        (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.map_whiskerR₂ (G.map₂ α) (η.comp a)))
      nat₃ := fun {a b f f' α α'} Φ =>
        (heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
          (P.map_whiskerL₂ _ _) (P.map_whiskerL₂ _ _) (P.map_whiskerL₃ (η.comp b) (F.map₃ Φ))).symm.trans <|
        (func_map₃_heq P (η.nat₁ f) (η.nat₁ f') (η.nat₂ α) (η.nat₂ α') (η.nat₃ Φ)).trans <|
        (heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
          (P.map_whiskerR₂ _ _) (P.map_whiskerR₂ _ _) (P.map_whiskerR₃ (G.map₃ Φ) (η.comp a))) }
  map₂ {F G η θ} μ :=
    { comp := fun a => P.map₂ (μ.comp a)
      nat₁ := fun {a b} f =>
        (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.map_whiskerR₂ (μ.comp b) (F.map₁ f))).symm.trans <|
        (func_map₂_heq P (η.nat₁ f) (θ.nat₁ f) (μ.nat₁ f)).trans <|
        (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.map_whiskerL₂ (G.map₁ f) (μ.comp a)))
      sigma_nat₂ := fun {a b f f'} α => by
        have hP_inter : HEq (P.map₃ (B.inter (μ.comp b) (F.map₂ α)))
                            (C.inter (P.map₂ (μ.comp b)) (P.map₂ (F.map₂ α))) :=
          heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
            (P.toGrayFunctor.map_interSrc _ _) (P.toGrayFunctor.map_interTgt _ _)
            (P.map_inter (μ.comp b) (F.map₂ α) _ _)
        have hP_interInv : HEq (P.map₃ (B.interInv (G.map₂ α) (μ.comp a)))
                               (C.interInv (P.map₂ (G.map₂ α)) (P.map₂ (μ.comp a))) :=
          heq_inv_of_heq (P.map_comp₁ _ _) (P.map_comp₁ _ _)
            (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.toGrayFunctor.map_interSrc _ _))
            (heq_of_eqToHom₁_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _) (P.toGrayFunctor.map_interTgt _ _))
            (heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
              (P.toGrayFunctor.map_interSrc _ _) (P.toGrayFunctor.map_interTgt _ _)
              (P.map_inter (G.map₂ α) (μ.comp a) _ _))
            (by rw [← P.map_vcomp₃, B.inter_inv_comp, P.map_id₃])
            (C.inter_comp_inv _ _)
        have hMid : HEq (P.map₃ (B.inter (μ.comp b) (F.map₂ α)))
                        (P.map₃ (B.interInv (G.map₂ α) (μ.comp a))) :=
          func_map₃_heq P (η.nat₁ f) (θ.nat₁ f')
            (gray_vcomp₂_heq (η.nat₁ f) (η.nat₁ f') (θ.nat₁ f') (μ.nat₁ f') (η.nat₂ α))
            (gray_vcomp₂_heq (η.nat₁ f) (θ.nat₁ f) (θ.nat₁ f') (θ.nat₂ α) (μ.nat₁ f))
            (μ.sigma_nat₂ α)
        exact hP_inter.symm.trans (hMid.trans hP_interInv) }
  map₃ {F G η θ μ μ'} Φ :=
    { comp := fun a => P.map₃ (Φ.comp a)
      nat₁ := fun {a b} f =>
        (heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
          (P.map_whiskerR₂ _ _) (P.map_whiskerR₂ _ _) (P.map_whiskerR₃ (Φ.comp b) (F.map₁ f))).symm.trans <|
        (func_map₃_heq P (η.nat₁ f) (θ.nat₁ f) (μ.nat₁ f) (μ'.nat₁ f) (Φ.nat₁ f)).trans <|
        (heq_of_eqToHom₂_conj (P.map_comp₁ _ _) (P.map_comp₁ _ _)
          (P.map_whiskerL₂ _ _) (P.map_whiskerL₂ _ _) (P.map_whiskerL₃ (G.map₁ f) (Φ.comp a))) }
  map_id₁ _ := StrictGrayTrans.ext fun a => P.map_id₁ _
  map_comp₁ _ _ := StrictGrayTrans.ext fun a => P.map_comp₁ _ _
  map_id₂ _ := GrayMod.ext fun a => P.map_id₂ _
  map_vcomp₂ _ _ := GrayMod.ext fun a => P.map_vcomp₂ _ _
  map_id₃ _ := GrayPert.ext fun a => P.map_id₃ _
  map_vcomp₃ _ _ := GrayPert.ext fun a => P.map_vcomp₃ _ _
  map_whiskerL₂ {_ _ _} κ {_ _} μ := GrayMod.ext fun a => by
    change (C.hom _ _).comp₁ _ _ = (C.hom _ _).comp₁ _ _
    simp only [core_eqToHom₂_comp]; exact P.map_whiskerL₂ (κ.comp a) (μ.comp a)
  map_whiskerR₂ {_ _ _ _ _} ν η := GrayMod.ext fun a => by
    change (C.hom _ _).comp₁ _ _ = (C.hom _ _).comp₁ _ _
    simp only [core_eqToHom₂_comp]; exact P.map_whiskerR₂ (ν.comp a) (η.comp a)
  map_inter {_ _ _ _ _ _ _} ν μ _ _ := GrayPert.ext fun a => by
    change (C.hom _ _).vcomp _ _ = (C.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (C.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact P.map_inter (ν.comp a) (μ.comp a)
        (P.toGrayFunctor.map_interSrc _ _) (P.toGrayFunctor.map_interTgt _ _)
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ := GrayPert.ext fun a => by
    change (C.hom _ _).vcomp _ _ = (C.hom _ _).vcomp _ _
    simp only [hom_eqToHom₂_comp]; exact P.map_hcomp₃ (Ψ.comp a) (Φ.comp a)
  map_whiskerL₃ {_ _ _} κ {_ _ _ _} Φ := GrayPert.ext fun a => by
    change (C.hom _ _).vcomp _ _ = (C.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (C.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact P.map_whiskerL₃ (κ.comp a) (Φ.comp a)
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ η := GrayPert.ext fun a => by
    change (C.hom _ _).vcomp _ _ = (C.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (C.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact P.map_whiskerR₃ (Ψ.comp a) (η.comp a)

/-- Helper: fix the first coordinate `γ : Γ.Obj` in `Γ × A`, giving `A → Γ × A`. -/
abbrev sliceLeft (Γ A : GrayCategory) (γ : Γ.Obj) :
    StrictGrayFunctor A (GrayCategory.prod Γ A) :=
  GrayCategory.prodPair (constObjFunctor A Γ γ) (StrictGrayFunctor.id A)

/-- Helper: fix the second coordinate `a : A.Obj` in `Γ × A`, giving `Γ → Γ × A`. -/
abbrev sliceRight (Γ A : GrayCategory) (a : A.Obj) :
    StrictGrayFunctor Γ (GrayCategory.prod Γ A) :=
  GrayCategory.prodPair (StrictGrayFunctor.id Γ) (constObjFunctor Γ A a)

private theorem prod_inter_id_right_left {Γ A : GrayCategory}
    {γ₁ γ₂ : Γ.Obj} {u u' : Γ.Hom₁ γ₁ γ₂} (β : Γ.Hom₂ u u')
    {a b : A.Obj} {f f' : A.Hom₁ a b} (α : A.Hom₂ f f') :
    HEq ((GrayCategory.prod Γ A).inter
          (⟨β, (A.hom b b).id₁ (A.id₁ b)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ b⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩) ⟨u', A.id₁ b⟩)
          (⟨(Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁), α⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨Γ.id₁ γ₁, f⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩) ⟨Γ.id₁ γ₁, f'⟩))
        ((GrayCategory.prod Γ A).interInv
          (⟨(Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂), α⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨Γ.id₁ γ₂, f⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩) ⟨Γ.id₁ γ₂, f'⟩)
          (⟨β, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u', A.id₁ a⟩)) := by
  -- In `Γ × A`, both sides are pairs of `(inter β id, inter id α)` and `(interInv id β, interInv α id)`,
  -- which are both `HEq` to `(id₂ β, id₂ α)` by (G3) and (G4)!
  have h1 : HEq (Γ.inter β ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                (Γ.interInv ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) β) :=
    (heq_inter_id_right Γ β (Γ.id₁ γ₁)).trans <|
    (s2_id₂_heq ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
      ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
      ((heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm)).trans <|
    (heq_interInv_id_left Γ (Γ.id₁ γ₂) β).symm
  have h2 : HEq (A.inter ((A.hom b b).id₁ (A.id₁ b)) α)
                (A.interInv α ((A.hom a a).id₁ (A.id₁ a))) :=
    (heq_inter_id_left A (A.id₁ b) α).trans <|
    (s2_id₂_heq ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
      ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
      ((heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm)).trans <|
    (heq_interInv_id_right A α (A.id₁ a)).symm
  have ha1_src : HEq (Γ.interSrc β ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                     (Γ.interTgt ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) β) := by
    rw [Γ.interSrc_id_right, Γ.interTgt_id_left]
    exact (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
  have ha2_src : HEq (A.interSrc ((A.hom b b).id₁ (A.id₁ b)) α)
                     (A.interTgt α ((A.hom a a).id₁ (A.id₁ a))) := by
    rw [A.interSrc_id_left, A.interTgt_id_right]
    exact (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
  have ha1_tgt : HEq (Γ.interTgt β ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                     (Γ.interSrc ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) β) := by
    rw [Γ.interTgt_id_right, Γ.interSrc_id_left]
    exact (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
  have ha2_tgt : HEq (A.interTgt ((A.hom b b).id₁ (A.id₁ b)) α)
                     (A.interSrc α ((A.hom a a).id₁ (A.id₁ a))) := by
    rw [A.interTgt_id_left, A.interSrc_id_right]
    exact (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
  exact prod_hom₃_heq
    ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
    ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
    ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
    ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
    ha1_src ha1_tgt ha2_src ha2_tgt h1 h2

/-- **Currying `curry F : Γ → GrayHom A B`:**
Given any strict Gray-functor `F : Γ × A → B`, currying produces a genuine strict
Gray-functor `Γ → GrayHom A B` (with `sigma_nat₂` verified automatically via G3 & G4!). -/
def curry {Γ A B : GrayCategory}
    (F : StrictGrayFunctor (GrayCategory.prod Γ A) B) :
    StrictGrayFunctor Γ (GrayHom A B) where
  map₀ γ := StrictGrayFunctor.comp F (sliceLeft Γ A γ)
  map₁ {γ₁ γ₂} u :=
    { comp := fun a => F.map₁ ⟨u, A.id₁ a⟩
      nat₁ := fun {a b} f => by
        change B.comp₁ (F.map₁ (⟨u, A.id₁ b⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩))
                       (F.map₁ (⟨Γ.id₁ γ₁, f⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩)) =
               B.comp₁ (F.map₁ (⟨Γ.id₁ γ₂, f⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩))
                       (F.map₁ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩))
        rw [← F.map_comp₁, ← F.map_comp₁]
        exact congrArg F.map₁ (sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
          (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm)))
      nat₂ := fun {a b f f'} α => by
        let u_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u, A.id₁ b⟩
        let u_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u, A.id₁ a⟩
        let f_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f⟩
        let f'_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f'⟩
        let f_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f⟩
        let f'_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f'⟩
        let α_1 : (GrayCategory.prod Γ A).Hom₂ f_1 f'_1 := ⟨(Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁), α⟩
        let α_2 : (GrayCategory.prod Γ A).Hom₂ f_2 f'_2 := ⟨(Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂), α⟩
        have hL := heq_of_eqToHom₁_conj (F.map_comp₁ u_b f_1) (F.map_comp₁ u_b f'_1) (F.map_whiskerL₂ u_b α_1)
        have hR := heq_of_eqToHom₁_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u_a) (F.map_whiskerR₂ α_2 u_a)
        have h1 : (GrayCategory.prod Γ A).comp₁ u_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have h2 : (GrayCategory.prod Γ A).comp₁ u_b f'_1 = (GrayCategory.prod Γ A).comp₁ f'_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f').trans (A.comp₁_id f').symm))
        have ha1 : HEq (Γ.whiskerL₂ u ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                       (Γ.whiskerR₂ ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) u) := by
          rw [Γ.whiskerL₂_id, Γ.whiskerR₂_id]
          exact s2_id₁_heq ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
        have ha2 : HEq (A.whiskerL₂ (A.id₁ b) α) (A.whiskerR₂ α (A.id₁ a)) :=
          (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
        have hMid : HEq (F.map₂ ((GrayCategory.prod Γ A).whiskerL₂ u_b α_1))
                        (F.map₂ ((GrayCategory.prod Γ A).whiskerR₂ α_2 u_a)) :=
          func_map₂_heq F h1 h2
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              ha1 ha2)
        exact hL.symm.trans (hMid.trans hR)
      nat₃ := fun {a b f f' α α'} Φ => by
        let u_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u, A.id₁ b⟩
        let u_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u, A.id₁ a⟩
        let f_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f⟩
        let f'_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f'⟩
        let f_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f⟩
        let f'_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f'⟩
        let α_1 : (GrayCategory.prod Γ A).Hom₂ f_1 f'_1 := ⟨(Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁), α⟩
        let α'_1 : (GrayCategory.prod Γ A).Hom₂ f_1 f'_1 := ⟨(Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁), α'⟩
        let α_2 : (GrayCategory.prod Γ A).Hom₂ f_2 f'_2 := ⟨(Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂), α⟩
        let α'_2 : (GrayCategory.prod Γ A).Hom₂ f_2 f'_2 := ⟨(Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂), α'⟩
        let Φ_1 : (GrayCategory.prod Γ A).Hom₃ α_1 α'_1 := ⟨(Γ.hom γ₁ γ₁).id₂ ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)), Φ⟩
        let Φ_2 : (GrayCategory.prod Γ A).Hom₃ α_2 α'_2 := ⟨(Γ.hom γ₂ γ₂).id₂ ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)), Φ⟩
        have hL := heq_of_eqToHom₂_conj (F.map_comp₁ u_b f_1) (F.map_comp₁ u_b f'_1)
          (F.map_whiskerL₂ u_b α_1) (F.map_whiskerL₂ u_b α'_1) (F.map_whiskerL₃ u_b Φ_1)
        have hR := heq_of_eqToHom₂_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u_a)
          (F.map_whiskerR₂ α_2 u_a) (F.map_whiskerR₂ α'_2 u_a) (F.map_whiskerR₃ Φ_2 u_a)
        have h1 : (GrayCategory.prod Γ A).comp₁ u_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have h2 : (GrayCategory.prod Γ A).comp₁ u_b f'_1 = (GrayCategory.prod Γ A).comp₁ f'_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f').trans (A.comp₁_id f').symm))
        have hq : HEq (Γ.whiskerL₂ u ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                      (Γ.whiskerR₂ ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) u) := by
          rw [Γ.whiskerL₂_id, Γ.whiskerR₂_id]
          exact s2_id₁_heq ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
        have ha1 : HEq (Γ.whiskerL₃ u ((Γ.hom γ₁ γ₁).id₂ ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁))))
                       (Γ.whiskerR₃ ((Γ.hom γ₂ γ₂).id₂ ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂))) u) := by
          rw [Γ.whiskerL₃_id, Γ.whiskerR₃_id, Γ.whiskerL₂_id, Γ.whiskerR₂_id]
          exact s2_id₂_heq ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (s2_id₁_heq ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm))
        have ha2 : HEq (A.whiskerL₃ (A.id₁ b) Φ) (A.whiskerR₃ Φ (A.id₁ a)) :=
          (heq_id_whiskerL₃ A Φ).trans (heq_whiskerR_id₃ A Φ).symm
        have hα1 : HEq (A.whiskerL₂ (A.id₁ b) α) (A.whiskerR₂ α (A.id₁ a)) :=
          (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
        have hα2 : HEq (A.whiskerL₂ (A.id₁ b) α') (A.whiskerR₂ α' (A.id₁ a)) :=
          (heq_id_whiskerL₂ A α').trans (heq_whiskerR_id₂ A α').symm
        have hMid : HEq (F.map₃ ((GrayCategory.prod Γ A).whiskerL₃ u_b Φ_1))
                        (F.map₃ ((GrayCategory.prod Γ A).whiskerR₃ Φ_2 u_a)) :=
          func_map₃_heq F h1 h2
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              hq hα1)
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              hq hα2)
            (prod_hom₃_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              hq hq hα1 hα2 ha1 ha2)
        exact hL.symm.trans (hMid.trans hR) }
  map₂ {γ₁ γ₂ u u'} β :=
    { comp := fun a => F.map₂ ⟨β, (A.hom a a).id₁ (A.id₁ a)⟩
      nat₁ := fun {a b} f => by
        let u_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u, A.id₁ b⟩
        let u'_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u', A.id₁ b⟩
        let u_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u, A.id₁ a⟩
        let u'_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u', A.id₁ a⟩
        let f_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f⟩
        let f_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f⟩
        let β_b : (GrayCategory.prod Γ A).Hom₂ u_b u'_b := ⟨β, (A.hom b b).id₁ (A.id₁ b)⟩
        let β_a : (GrayCategory.prod Γ A).Hom₂ u_a u'_a := ⟨β, (A.hom a a).id₁ (A.id₁ a)⟩
        have hL := heq_of_eqToHom₁_conj (F.map_comp₁ u_b f_1) (F.map_comp₁ u'_b f_1) (F.map_whiskerR₂ β_b f_1)
        have hR := heq_of_eqToHom₁_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f_2 u'_a) (F.map_whiskerL₂ f_2 β_a)
        have h1 : (GrayCategory.prod Γ A).comp₁ u_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have h2 : (GrayCategory.prod Γ A).comp₁ u'_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u'_a :=
          sigma_ext ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have hb1 : HEq (Γ.whiskerR₂ β (Γ.id₁ γ₁)) (Γ.whiskerL₂ (Γ.id₁ γ₂) β) :=
          (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
        have hb2 : HEq (A.whiskerR₂ ((A.hom b b).id₁ (A.id₁ b)) f)
                       (A.whiskerL₂ f ((A.hom a a).id₁ (A.id₁ a))) := by
          rw [A.whiskerR₂_id, A.whiskerL₂_id]
          exact s2_id₁_heq ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
        have hMid : HEq (F.map₂ ((GrayCategory.prod Γ A).whiskerR₂ β_b f_1))
                        (F.map₂ ((GrayCategory.prod Γ A).whiskerL₂ f_2 β_a)) :=
          func_map₂_heq F h1 h2
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              hb1 hb2)
        exact hL.symm.trans (hMid.trans hR)
      sigma_nat₂ := fun {a b f f'} α => by
        let u_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u, A.id₁ b⟩
        let u'_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u', A.id₁ b⟩
        let u_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u, A.id₁ a⟩
        let u'_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u', A.id₁ a⟩
        let f_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f⟩
        let f'_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f'⟩
        let f_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f⟩
        let f'_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f'⟩
        let β_b : (GrayCategory.prod Γ A).Hom₂ u_b u'_b := ⟨β, (A.hom b b).id₁ (A.id₁ b)⟩
        let α_1 : (GrayCategory.prod Γ A).Hom₂ f_1 f'_1 := ⟨(Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁), α⟩
        let α_2 : (GrayCategory.prod Γ A).Hom₂ f_2 f'_2 := ⟨(Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂), α⟩
        let β_a : (GrayCategory.prod Γ A).Hom₂ u_a u'_a := ⟨β, (A.hom a a).id₁ (A.id₁ a)⟩
        have hF1 : HEq (F.map₃ ((GrayCategory.prod Γ A).inter β_b α_1))
                       (B.inter (F.map₂ β_b) (F.map₂ α_1)) :=
          heq_of_eqToHom₂_conj (F.map_comp₁ u_b f_1) (F.map_comp₁ u'_b f'_1)
            (F.toGrayFunctor.map_interSrc β_b α_1) (F.toGrayFunctor.map_interTgt β_b α_1)
            (F.map_inter β_b α_1 _ _)
        have hF2 : HEq (F.map₃ ((GrayCategory.prod Γ A).interInv α_2 β_a))
                       (B.interInv (F.map₂ α_2) (F.map₂ β_a)) :=
          heq_inv_of_heq (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u'_a)
            (heq_of_eqToHom₁_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u'_a) (F.toGrayFunctor.map_interSrc α_2 β_a))
            (heq_of_eqToHom₁_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u'_a) (F.toGrayFunctor.map_interTgt α_2 β_a))
            (heq_of_eqToHom₂_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f'_2 u'_a)
              (F.toGrayFunctor.map_interSrc α_2 β_a) (F.toGrayFunctor.map_interTgt α_2 β_a)
              (F.map_inter α_2 β_a _ _))
            (by rw [← F.map_vcomp₃, (GrayCategory.prod Γ A).inter_inv_comp, F.map_id₃])
            (B.inter_comp_inv _ _)
        have hMid : HEq (F.map₃ ((GrayCategory.prod Γ A).inter β_b α_1))
                        (F.map₃ ((GrayCategory.prod Γ A).interInv α_2 β_a)) := by
          have hs1 : (GrayCategory.prod Γ A).comp₁ u_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u_a :=
            sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
          have hs2 : (GrayCategory.prod Γ A).comp₁ u'_b f'_1 = (GrayCategory.prod Γ A).comp₁ f'_2 u'_a :=
            sigma_ext ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              (heq_of_eq ((A.id_comp₁ f').trans (A.comp₁_id f').symm))
          have ha1_src : HEq (Γ.interSrc β ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                             (Γ.interTgt ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) β) := by
            rw [Γ.interSrc_id_right, Γ.interTgt_id_left]
            exact (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
          have ha2_src : HEq (A.interSrc ((A.hom b b).id₁ (A.id₁ b)) α)
                             (A.interTgt α ((A.hom a a).id₁ (A.id₁ a))) := by
            rw [A.interSrc_id_left, A.interTgt_id_right]
            exact (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
          have ha1_tgt : HEq (Γ.interTgt β ((Γ.hom γ₁ γ₁).id₁ (Γ.id₁ γ₁)))
                             (Γ.interSrc ((Γ.hom γ₂ γ₂).id₁ (Γ.id₁ γ₂)) β) := by
            rw [Γ.interTgt_id_right, Γ.interSrc_id_left]
            exact (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
          have ha2_tgt : HEq (A.interTgt ((A.hom b b).id₁ (A.id₁ b)) α)
                             (A.interSrc α ((A.hom a a).id₁ (A.id₁ a))) := by
            rw [A.interTgt_id_left, A.interSrc_id_right]
            exact (heq_id_whiskerL₂ A α).trans (heq_whiskerR_id₂ A α).symm
          exact func_map₃_heq F hs1 hs2
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              ha1_src ha2_src)
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f').trans (A.comp₁_id f').symm)
              ha1_tgt ha2_tgt)
            (prod_inter_id_right_left β α)
        exact hF1.symm.trans (hMid.trans hF2) }
  map₃ {γ₁ γ₂ u u' β β'} Φ :=
    { comp := fun a => F.map₃ ⟨Φ, (A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a))⟩
      nat₁ := fun {a b} f => by
        let u_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u, A.id₁ b⟩
        let u'_b : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, b⟩ ⟨γ₂, b⟩ := ⟨u', A.id₁ b⟩
        let u_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u, A.id₁ a⟩
        let u'_a : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩ := ⟨u', A.id₁ a⟩
        let f_1 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₁, b⟩ := ⟨Γ.id₁ γ₁, f⟩
        let f_2 : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₂, b⟩ := ⟨Γ.id₁ γ₂, f⟩
        let β_b : (GrayCategory.prod Γ A).Hom₂ u_b u'_b := ⟨β, (A.hom b b).id₁ (A.id₁ b)⟩
        let β'_b : (GrayCategory.prod Γ A).Hom₂ u_b u'_b := ⟨β', (A.hom b b).id₁ (A.id₁ b)⟩
        let β_a : (GrayCategory.prod Γ A).Hom₂ u_a u'_a := ⟨β, (A.hom a a).id₁ (A.id₁ a)⟩
        let β'_a : (GrayCategory.prod Γ A).Hom₂ u_a u'_a := ⟨β', (A.hom a a).id₁ (A.id₁ a)⟩
        let Φ_b : (GrayCategory.prod Γ A).Hom₃ β_b β'_b := ⟨Φ, (A.hom b b).id₂ ((A.hom b b).id₁ (A.id₁ b))⟩
        let Φ_a : (GrayCategory.prod Γ A).Hom₃ β_a β'_a := ⟨Φ, (A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a))⟩
        have hL := heq_of_eqToHom₂_conj (F.map_comp₁ u_b f_1) (F.map_comp₁ u'_b f_1)
          (F.map_whiskerR₂ β_b f_1) (F.map_whiskerR₂ β'_b f_1) (F.map_whiskerR₃ Φ_b f_1)
        have hR := heq_of_eqToHom₂_conj (F.map_comp₁ f_2 u_a) (F.map_comp₁ f_2 u'_a)
          (F.map_whiskerL₂ f_2 β_a) (F.map_whiskerL₂ f_2 β'_a) (F.map_whiskerL₃ f_2 Φ_a)
        have h1 : (GrayCategory.prod Γ A).comp₁ u_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u_a :=
          sigma_ext ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have h2 : (GrayCategory.prod Γ A).comp₁ u'_b f_1 = (GrayCategory.prod Γ A).comp₁ f_2 u'_a :=
          sigma_ext ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
            (heq_of_eq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have hb1_1 := (heq_whiskerR_id₂ Γ β).trans (heq_id_whiskerL₂ Γ β).symm
        have hb1_2 := (heq_whiskerR_id₂ Γ β').trans (heq_id_whiskerL₂ Γ β').symm
        have hb2_2 : HEq (A.whiskerR₂ ((A.hom b b).id₁ (A.id₁ b)) f)
                         (A.whiskerL₂ f ((A.hom a a).id₁ (A.id₁ a))) := by
          rw [A.whiskerR₂_id, A.whiskerL₂_id]
          exact s2_id₁_heq ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
        have hb1_3 := (heq_whiskerR_id₃ Γ Φ).trans (heq_id_whiskerL₃ Γ Φ).symm
        have hb2_3 : HEq (A.whiskerR₃ ((A.hom b b).id₂ ((A.hom b b).id₁ (A.id₁ b))) f)
                         (A.whiskerL₃ f ((A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a)))) := by
          rw [A.whiskerR₃_id, A.whiskerL₃_id, A.whiskerR₂_id, A.whiskerL₂_id]
          exact s2_id₂_heq ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
            ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
            (s2_id₁_heq ((A.id_comp₁ f).trans (A.comp₁_id f).symm))
        have hMid : HEq (F.map₃ ((GrayCategory.prod Γ A).whiskerR₃ Φ_b f_1))
                        (F.map₃ ((GrayCategory.prod Γ A).whiskerL₃ f_2 Φ_a)) :=
          func_map₃_heq F h1 h2
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              hb1_1 hb2_2)
            (prod_hom₂_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              hb1_2 hb2_2)
            (prod_hom₃_heq
              ((Γ.comp₁_id u).trans (Γ.id_comp₁ u).symm)
              ((Γ.comp₁_id u').trans (Γ.id_comp₁ u').symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              ((A.id_comp₁ f).trans (A.comp₁_id f).symm)
              hb1_1 hb1_2 hb2_2 hb2_2 hb1_3 hb2_3)
        exact hL.symm.trans (hMid.trans hR) }
  map_id₁ γ := StrictGrayTrans.ext fun a => F.map_id₁ ⟨γ, a⟩
  map_comp₁ {γ₁ γ₂ γ₃} v u := StrictGrayTrans.ext fun a => by
    change F.map₁ (⟨Γ.comp₁ v u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₃, a⟩) =
           B.comp₁ (F.map₁ (⟨v, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₂, a⟩ ⟨γ₃, a⟩))
                   (F.map₁ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩))
    rw [← F.map_comp₁]
    exact congrArg F.map₁ (sigma_ext rfl (heq_of_eq (A.id_comp₁ (A.id₁ a)).symm))
  map_id₂ {γ₁ γ₂} u := GrayMod.ext fun a =>
    F.map_id₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩)
  map_vcomp₂ {γ₁ γ₂ u₁ u₂ u₃} β₂ β₁ := GrayMod.ext fun a => by
    change F.map₂ (⟨(Γ.hom γ₁ γ₂).comp₁ β₂ β₁, (A.hom a a).id₁ (A.id₁ a)⟩ :
             (GrayCategory.prod Γ A).Hom₂ (⟨u₁, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u₃, A.id₁ a⟩) =
           (B.hom _ _).comp₁
             (F.map₂ (⟨β₂, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u₂, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u₃, A.id₁ a⟩))
             (F.map₂ (⟨β₁, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u₁, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u₂, A.id₁ a⟩))
    rw [← F.map_vcomp₂]
    exact congrArg F.map₂ (sigma_ext rfl (heq_of_eq ((A.hom a a).id_comp₁ _).symm))
  map_id₃ {γ₁ γ₂ u u'} β := GrayPert.ext fun a =>
    F.map_id₃ (⟨β, (A.hom a a).id₁ (A.id₁ a)⟩ :
      (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u', A.id₁ a⟩)
  map_vcomp₃ {γ₁ γ₂ u u' β₁ β₂ β₃} Ψ Φ := GrayPert.ext fun a => by
    change F.map₃ (⟨(Γ.hom γ₁ γ₂).vcomp Ψ Φ, (A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a))⟩ :
             (GrayCategory.prod Γ A).Hom₃
               (⟨β₁, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u', A.id₁ a⟩)
               ⟨β₃, (A.hom a a).id₁ (A.id₁ a)⟩) =
           (B.hom _ _).vcomp
             (F.map₃ (⟨Ψ, (A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a))⟩ :
               (GrayCategory.prod Γ A).Hom₃
                 (⟨β₂, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u', A.id₁ a⟩)
                 ⟨β₃, (A.hom a a).id₁ (A.id₁ a)⟩))
             (F.map₃ (⟨Φ, (A.hom a a).id₂ ((A.hom a a).id₁ (A.id₁ a))⟩ :
               (GrayCategory.prod Γ A).Hom₃
                 (⟨β₁, (A.hom a a).id₁ (A.id₁ a)⟩ : (GrayCategory.prod Γ A).Hom₂ (⟨u, A.id₁ a⟩ : (GrayCategory.prod Γ A).Hom₁ ⟨γ₁, a⟩ ⟨γ₂, a⟩) ⟨u', A.id₁ a⟩)
                 ⟨β₂, (A.hom a a).id₁ (A.id₁ a)⟩))
    rw [← F.map_vcomp₃]
    exact congrArg F.map₃ (sigma_ext rfl (heq_of_eq ((A.hom a a).id_vcomp _).symm))
  map_whiskerL₂ {_ _ _} v {_ _} β := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [core_eqToHom₂_comp]
    exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_whiskerL₂ v β
  map_whiskerR₂ {_ _ _ _ _} γ u := GrayMod.ext fun a => by
    change (B.hom _ _).comp₁ _ _ = (B.hom _ _).comp₁ _ _
    simp only [core_eqToHom₂_comp]
    exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_whiskerR₂ γ u
  map_inter {_ _ _ _ _ _ _} γ β _ _ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_inter γ β
        ((StrictGrayFunctor.comp F (sliceRight Γ A a)).toGrayFunctor.map_interSrc γ β)
        ((StrictGrayFunctor.comp F (sliceRight Γ A a)).toGrayFunctor.map_interTgt γ β)
  map_hcomp₃ {_ _ _ _ _ _ _ _ _} Ψ Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_eqToHom₂_comp]
    exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_hcomp₃ Ψ Φ
  map_whiskerL₃ {_ _ _} v {_ _ _ _} Φ := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_whiskerL₃ v Φ
  map_whiskerR₃ {_ _ _ _ _ _ _} Ψ u := GrayPert.ext fun a => by
    change (B.hom _ _).vcomp _ _ = (B.hom _ _).vcomp _ _
    simp only [hom_whiskerL_comp, hom_whiskerR_comp, hom_eqToHom₂_comp]
    apply nat_square_congr (B.hom _ _)
    · exact core_eqToHom₂_comp _ a
    · exact core_eqToHom₂_comp _ a
    · exact (StrictGrayFunctor.comp F (sliceRight Γ A a)).map_whiskerR₃ Ψ u

private theorem grayPert_heq {A B : GrayCategory} {F₁ G₁ F₂ G₂ : StrictGrayFunctor A B}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ θ₁ : StrictGrayTrans F₁ G₁} {η₂ θ₂ : StrictGrayTrans F₂ G₂}
    (hη : HEq η₁ η₂) (hθ : HEq θ₁ θ₂)
    {μ₁ ν₁ : GrayMod η₁ θ₁} {μ₂ ν₂ : GrayMod η₂ θ₂}
    (hμ : HEq μ₁ μ₂) (hν : HEq ν₁ ν₂)
    {Φ₁ : GrayPert μ₁ ν₁} {Φ₂ : GrayPert μ₂ ν₂}
    (hc : ∀ a, HEq (Φ₁.comp a) (Φ₂.comp a)) :
    HEq Φ₁ Φ₂ := by
  subst hF; subst hG; cases hη; cases hθ; cases hμ; cases hν
  exact heq_of_eq (GrayPert.ext fun a => eq_of_heq (hc a))

/-- **Exact Pointwise β-Law for `GrayHom.curry`:**
`evalPt a ∘ curry F = F ∘ sliceRight Γ A a`. -/
theorem curry_evalPt {Γ A B : GrayCategory}
    (F : StrictGrayFunctor (GrayCategory.prod Γ A) B) (a : A.Obj) :
    StrictGrayFunctor.comp (evalPt a) (curry F) =
      StrictGrayFunctor.comp F (sliceRight Γ A a) :=
  StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl)
    (fun _ => by
      dsimp only [StrictGrayFunctor.comp, evalPt, curry, sliceRight, constObjFunctor,
        GrayCategory.prodPair, StrictGrayFunctor.id]
      exact HEq.rfl)
    (fun _ => by
      dsimp only [StrictGrayFunctor.comp, evalPt, curry, sliceRight, constObjFunctor,
        GrayCategory.prodPair, StrictGrayFunctor.id]
      exact HEq.rfl)

/-- **Naturality of `curry` under Postcomposition:**
`postComp P ∘ curry F = curry (P ∘ F)`. -/
theorem postComp_curry {Γ A B C : GrayCategory}
    (P : StrictGrayFunctor B C)
    (F : StrictGrayFunctor (GrayCategory.prod Γ A) B) :
    StrictGrayFunctor.comp (postComp P) (curry F) =
      curry (StrictGrayFunctor.comp P F) :=
  StrictGrayFunctor.ext
    (fun _ => StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl))
    (fun _ => heq_of_eq (StrictGrayTrans.ext fun _ => rfl))
    (fun _ => heq_of_eq (GrayMod.ext fun _ => rfl))
    (fun Φ =>
      grayPert_heq
        (Φ₁ := (StrictGrayFunctor.comp (postComp P) (curry F)).map₃ Φ)
        (Φ₂ := (curry (StrictGrayFunctor.comp P F)).map₃ Φ)
        (StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (heq_of_eq (StrictGrayTrans.ext fun _ => rfl))
        (heq_of_eq (StrictGrayTrans.ext fun _ => rfl))
        (heq_of_eq (GrayMod.ext fun _ => rfl))
        (heq_of_eq (GrayMod.ext fun _ => rfl))
        (fun _ => HEq.rfl))

end GrayHom

/-! ## 5. Internal Dependent Π-Type (`depPiDisplay`) as a Genuine `GrayDisplay Γ` -/

/-- **Internal Dependent Π-Type (`Γ ⊢ Π (x : A), B(γ, x)`):**
Given a context `Γ`, a domain Gray-category `A`, and a genuinely context-dependent
display map `B : GrayDisplay (Γ × A)`, the dependent function space `depPiDisplay Γ A B`
is the strict pullback of `postComp B.proj : [A, B.total] → [A, Γ × A]` along the
canonical curried identity `curry (id (Γ × A)) : Γ → [A, Γ × A]`.
Its fiber over `γ : Γ.Obj` consists of strict Gray-sections of `B` over `{γ} × A`,
and its total space is a full weak `GPSTricategory`. -/
abbrev depPiDisplay (Γ A : GrayCategory) (B : GrayDisplay (GrayCategory.prod Γ A)) :
    GrayDisplay Γ :=
  GrayDisplay.pullback
    (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
    ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩

/-- **Theorem (Internal Dependent Π-Type is a Full Weak GPS Tricategory):** -/
abbrev depPiDisplay.toGPSTricategory (Γ A : GrayCategory)
    (B : GrayDisplay (GrayCategory.prod Γ A)) : GPSTricategory :=
  (depPiDisplay Γ A B).total.toGPSTricategory

namespace DepPiGray

/-- **Dependent Π-Introduction (`lam`):**
Abstracts any dependent section `b : GraySection (Γ × A) B` (i.e. `Γ, x : A ⊢ b : B`)
into a genuine section `Γ ⊢ λ x. b : Π (x : A), B(x)` of `depPiDisplay Γ A B`. -/
def lam {Γ A : GrayCategory} {B : GrayDisplay (GrayCategory.prod Γ A)}
    (b : GraySection (GrayCategory.prod Γ A) B) :
    GraySection Γ (depPiDisplay Γ A B) where
  toFunctor := PullbackGray.pair (StrictGrayFunctor.id Γ) (GrayHom.curry b.toFunctor) (by
    rw [StrictGrayFunctor.comp_id, GrayHom.postComp_curry, b.section_law])
  section_law := rfl

/-- **Dependent Π-Elimination at a Point (`appPt`):**
Evaluates a section `f : GraySection Γ (depPiDisplay Γ A B)` at any 0-cell `a : A.Obj`,
producing a `DependentSection B` lying strictly over the constant section `a`. -/
def appPt {Γ A : GrayCategory} {B : GrayDisplay (GrayCategory.prod Γ A)}
    (f : GraySection Γ (depPiDisplay Γ A B)) (a : A.Obj) :
    DependentSection B (GraySection.ofFunctor (GrayHom.constObjFunctor Γ A a)) where
  toFunctor :=
    StrictGrayFunctor.comp (GrayHom.evalPt a)
      (StrictGrayFunctor.comp
        (PullbackGray.snd (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
          ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩)
        f.toFunctor)
  over_section := by
    have hcomm :
        StrictGrayFunctor.comp (GrayHom.postComp B.proj)
          (StrictGrayFunctor.comp
            (PullbackGray.snd (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
              ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩)
            f.toFunctor) =
        GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)) := by
      have h1 :
          StrictGrayFunctor.comp (GrayHom.postComp B.proj)
            (PullbackGray.snd (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
              ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩) =
          StrictGrayFunctor.comp (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
            (PullbackGray.fst (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
              ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩) :=
        StrictGrayFunctor.ext
          (fun x => x.2.symm) (fun u => u.2.symm) (fun α => α.2.symm) (fun Φ => Φ.2.symm)
      rw [← StrictGrayFunctor.comp_assoc, h1, StrictGrayFunctor.comp_assoc,
          f.section_law, StrictGrayFunctor.comp_id]
    have hev :
        StrictGrayFunctor.comp B.proj (GrayHom.evalPt a) =
        StrictGrayFunctor.comp (GrayHom.evalPt a) (GrayHom.postComp B.proj) :=
      StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    rw [← StrictGrayFunctor.comp_assoc, hev, StrictGrayFunctor.comp_assoc, hcomm,
        GrayHom.curry_evalPt, StrictGrayFunctor.id_comp]
    rfl

/-- **Exact Curried Projection Law (`lam_snd`):**
Projecting `DepPiGray.lam b` to `GrayHom A B.total` recovers `GrayHom.curry b.toFunctor`. -/
theorem lam_snd {Γ A : GrayCategory} {B : GrayDisplay (GrayCategory.prod Γ A)}
    (b : GraySection (GrayCategory.prod Γ A) B) :
    StrictGrayFunctor.comp
      (PullbackGray.snd (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ A)))
        ⟨GrayHom A B.total, GrayHom.postComp B.proj⟩)
      (lam b).toFunctor =
    GrayHom.curry b.toFunctor :=
  StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- **Exact Dependent Π-β Law (`betaPt`):**
Evaluating `DepPiGray.lam b` at any point `a : A.Obj` computes strictly to
`b ∘ ⟨id Γ, const a⟩`. -/
theorem betaPt {Γ A : GrayCategory} {B : GrayDisplay (GrayCategory.prod Γ A)}
    (b : GraySection (GrayCategory.prod Γ A) B) (a : A.Obj) :
    (appPt (lam b) a).toFunctor =
      StrictGrayFunctor.comp b.toFunctor (GrayHom.sliceRight Γ A a) := by
  change StrictGrayFunctor.comp (GrayHom.evalPt a) _ = _
  rw [lam_snd b, GrayHom.curry_evalPt]

end DepPiGray

/-! ## 6. Koszul Non-Degeneracy (`-1 ≠ +1`) inside `GrayHom` & `depPiDisplay` -/

/-- **Theorem (Koszul Non-Degeneracy of Internal Hom `GrayHom A ℱ_DHTT(Ξ_dir)`):**
For any inhabited Gray-category `A` (`a₀ : A.Obj`), the internal Gray-hom
`H := GrayHom A (dhttGrayCategory dirOddComputad.toComputad3)` has a strictly
non-trivial Gray interchanger `Σ^H_{β, α}` whose evaluation at `a₀` followed by
`superFunctor` yields Koszul sign `-1` (`true`). -/
theorem grayHom_preserves_nondegeneracy (A : GrayCategory) (a₀ : A.Obj) :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let H := GrayHom A G
    let C := GrayHom.constFun A G
    let f : H.Hom₁ (C.map₀ .x0) (C.map₀ .x1) := C.map₁ (Path1.single NonDegeneracy.DirGen1.f)
    let f' : H.Hom₁ (C.map₀ .x0) (C.map₀ .x1) := C.map₁ (Path1.single NonDegeneracy.DirGen1.f')
    let g : H.Hom₁ (C.map₀ .x1) (C.map₀ .x2) := C.map₁ (Path1.single NonDegeneracy.DirGen1.g)
    let g' : H.Hom₁ (C.map₀ .x1) (C.map₀ .x2) := C.map₁ (Path1.single NonDegeneracy.DirGen1.g')
    let α : H.Hom₂ f f' := C.map₂ NonDegeneracy.dirAlpha
    let β : H.Hom₂ g g' := C.map₂ NonDegeneracy.dirBeta
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      ((GrayHom.evalPt a₀).map₃ (H.inter β α))) = true :=
  NonDegeneracy.dirOdd_inter_sign

/-- **Theorem (Koszul Non-Degeneracy of Internal Dependent Π-Type `depPiDisplay`):**
In the internal dependent Π-type `P := depPiDisplay ◇ ℱ_DHTT(Ξ_dir) (weaken (◇ × ℱ_DHTT(Ξ_dir)) ℱ_DHTT(Ξ_dir))`,
the total Gray-category carries a strictly non-trivial 3-cell interchanger evaluating
under `prodSnd ∘ evalPt .x0 ∘ PullbackGray.snd` to Koszul sign `-1` (`true`). -/
theorem depPi_preserves_nondegeneracy :
    let G := dhttGrayCategory NonDegeneracy.dirOddComputad.toComputad3
    let Γ := GrayCategory.terminal
    let B := GrayDisplay.weaken (GrayCategory.prod Γ G) G
    let P := (depPiDisplay Γ G B).total
    let liftObj (x : G.Obj) : P.Obj :=
      ⟨((), GrayCategory.prodPair (GrayHom.sliceLeft Γ G ()) (GrayHom.constObjFunctor G G x)),
       StrictGrayFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)⟩
    let lift1 {x y : G.Obj} (u : G.Hom₁ x y) : P.Hom₁ (liftObj x) (liftObj y) :=
      ⟨((),
        { comp := fun a => ⟨⟨(), G.id₁ a⟩, u⟩
          nat₁ := fun {a b} p => sigma_ext
            (sigma_ext rfl (heq_of_eq ((G.id_comp₁ p).trans (G.comp₁_id p).symm)))
            (heq_of_eq ((G.comp₁_id u).trans (G.id_comp₁ u).symm))
          nat₂ := fun {a b p p'} γ => by
            let id_b : (GrayCategory.prod Γ G).Hom₁ ⟨(), b⟩ ⟨(), b⟩ := ⟨(), G.id₁ b⟩
            let id_a : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), a⟩ := ⟨(), G.id₁ a⟩
            let p_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p⟩
            let p'_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p'⟩
            let γ_1 : (GrayCategory.prod Γ G).Hom₂ p_1 p'_1 := ⟨(), γ⟩
            have ha1 : HEq ((GrayCategory.prod Γ G).whiskerL₂ id_b γ_1)
                           ((GrayCategory.prod Γ G).whiskerR₂ γ_1 id_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl ((heq_id_whiskerL₂ G γ).trans (heq_whiskerR_id₂ G γ).symm)
            have ha2 : HEq (G.whiskerL₂ u ((G.hom x x).id₁ (G.id₁ x)))
                           (G.whiskerR₂ ((G.hom y y).id₁ (G.id₁ y)) u) := by
              rw [G.whiskerL₂_id, G.whiskerR₂_id]
              exact s2_id₁_heq ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
            have hfp : (GrayCategory.prod Γ G).comp₁ id_b p_1 = (GrayCategory.prod Γ G).comp₁ p_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p).trans (G.comp₁_id p).symm))
            have hfp' : (GrayCategory.prod Γ G).comp₁ id_b p'_1 = (GrayCategory.prod Γ G).comp₁ p'_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p').trans (G.comp₁_id p').symm))
            exact prod_hom₂_heq (A := GrayCategory.prod Γ G) (B := G)
              hfp hfp'
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ha1 ha2
          nat₃ := fun {a b p p' γ γ'} Φ => by
            let id_b : (GrayCategory.prod Γ G).Hom₁ ⟨(), b⟩ ⟨(), b⟩ := ⟨(), G.id₁ b⟩
            let id_a : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), a⟩ := ⟨(), G.id₁ a⟩
            let p_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p⟩
            let p'_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p'⟩
            let γ_1 : (GrayCategory.prod Γ G).Hom₂ p_1 p'_1 := ⟨(), γ⟩
            let γ'_1 : (GrayCategory.prod Γ G).Hom₂ p_1 p'_1 := ⟨(), γ'⟩
            let Φ_1 : (GrayCategory.prod Γ G).Hom₃ γ_1 γ'_1 := ⟨(), Φ⟩
            have hg1 := (heq_id_whiskerL₂ G γ).trans (heq_whiskerR_id₂ G γ).symm
            have hg2 := (heq_id_whiskerL₂ G γ').trans (heq_whiskerR_id₂ G γ').symm
            have ha1_1 : HEq ((GrayCategory.prod Γ G).whiskerL₂ id_b γ_1)
                             ((GrayCategory.prod Γ G).whiskerR₂ γ_1 id_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl hg1
            have ha1_2 : HEq ((GrayCategory.prod Γ G).whiskerL₂ id_b γ'_1)
                             ((GrayCategory.prod Γ G).whiskerR₂ γ'_1 id_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl hg2
            have ha1_3 : HEq ((GrayCategory.prod Γ G).whiskerL₃ id_b Φ_1)
                             ((GrayCategory.prod Γ G).whiskerR₃ Φ_1 id_a) :=
              prod_hom₃_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ())
                (α₁ := ()) (α₁' := ()) (α₂ := ()) (α₂' := ()) (Φ₁ := ()) (Φ₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl HEq.rfl hg1 hg2
                HEq.rfl ((heq_id_whiskerL₃ G Φ).trans (heq_whiskerR_id₃ G Φ).symm)
            have hq2 : HEq (G.whiskerL₂ u ((G.hom x x).id₁ (G.id₁ x)))
                           (G.whiskerR₂ ((G.hom y y).id₁ (G.id₁ y)) u) := by
              rw [G.whiskerL₂_id, G.whiskerR₂_id]
              exact s2_id₁_heq ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
            have ha2_3 : HEq (G.whiskerL₃ u ((G.hom x x).id₂ ((G.hom x x).id₁ (G.id₁ x))))
                             (G.whiskerR₃ ((G.hom y y).id₂ ((G.hom y y).id₁ (G.id₁ y))) u) := by
              rw [G.whiskerL₃_id, G.whiskerR₃_id, G.whiskerL₂_id, G.whiskerR₂_id]
              exact s2_id₂_heq ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
                ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
                (s2_id₁_heq ((G.comp₁_id u).trans (G.id_comp₁ u).symm))
            have hfp : (GrayCategory.prod Γ G).comp₁ id_b p_1 = (GrayCategory.prod Γ G).comp₁ p_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p).trans (G.comp₁_id p).symm))
            have hfp' : (GrayCategory.prod Γ G).comp₁ id_b p'_1 = (GrayCategory.prod Γ G).comp₁ p'_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p').trans (G.comp₁_id p').symm))
            exact prod_hom₃_heq (A := GrayCategory.prod Γ G) (B := G)
              hfp hfp'
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ha1_1 ha1_2 hq2 hq2 ha1_3 ha2_3 }),
       heq_of_eq (StrictGrayTrans.ext fun _ => rfl)⟩
    let lift2 {x y : G.Obj} {u u' : G.Hom₁ x y} (δ : G.Hom₂ u u') :
        P.Hom₂ (lift1 u) (lift1 u') :=
      ⟨((),
        { comp := fun a => ⟨⟨(), (G.hom a a).id₁ (G.id₁ a)⟩, δ⟩
          nat₁ := fun {a b} p => by
            let id_b : (GrayCategory.prod Γ G).Hom₁ ⟨(), b⟩ ⟨(), b⟩ := ⟨(), G.id₁ b⟩
            let id_a : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), a⟩ := ⟨(), G.id₁ a⟩
            let p_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p⟩
            let id2_b : (GrayCategory.prod Γ G).Hom₂ id_b id_b := ⟨(), (G.hom b b).id₁ (G.id₁ b)⟩
            let id2_a : (GrayCategory.prod Γ G).Hom₂ id_a id_a := ⟨(), (G.hom a a).id₁ (G.id₁ a)⟩
            have ha1_g : HEq (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) p)
                             (G.whiskerL₂ p ((G.hom a a).id₁ (G.id₁ a))) := by
              rw [G.whiskerR₂_id, G.whiskerL₂_id]
              exact s2_id₁_heq ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
            have ha1 : HEq ((GrayCategory.prod Γ G).whiskerR₂ id2_b p_1)
                           ((GrayCategory.prod Γ G).whiskerL₂ p_1 id2_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                HEq.rfl ha1_g
            have ha2 : HEq (G.whiskerR₂ δ (G.id₁ x)) (G.whiskerL₂ (G.id₁ y) δ) :=
              (heq_whiskerR_id₂ G δ).trans (heq_id_whiskerL₂ G δ).symm
            have hfp : (GrayCategory.prod Γ G).comp₁ id_b p_1 = (GrayCategory.prod Γ G).comp₁ p_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p).trans (G.comp₁_id p).symm))
            exact prod_hom₂_heq (A := GrayCategory.prod Γ G) (B := G)
              hfp hfp
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ((G.comp₁_id u').trans (G.id_comp₁ u').symm)
              ha1 ha2
          sigma_nat₂ := fun {a b p p'} γ => by
            let id_b : (GrayCategory.prod Γ G).Hom₁ ⟨(), b⟩ ⟨(), b⟩ := ⟨(), G.id₁ b⟩
            let id_a : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), a⟩ := ⟨(), G.id₁ a⟩
            let p_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p⟩
            let p'_1 : (GrayCategory.prod Γ G).Hom₁ ⟨(), a⟩ ⟨(), b⟩ := ⟨(), p'⟩
            let id2_b : (GrayCategory.prod Γ G).Hom₂ id_b id_b := ⟨(), (G.hom b b).id₁ (G.id₁ b)⟩
            let id2_a : (GrayCategory.prod Γ G).Hom₂ id_a id_a := ⟨(), (G.hom a a).id₁ (G.id₁ a)⟩
            let γ_1 : (GrayCategory.prod Γ G).Hom₂ p_1 p'_1 := ⟨(), γ⟩
            have hi1 : HEq (G.inter ((G.hom b b).id₁ (G.id₁ b)) γ)
                           (G.interInv γ ((G.hom a a).id₁ (G.id₁ a))) :=
              (heq_inter_id_left G (G.id₁ b) γ).trans <|
              (s2_id₂_heq ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                ((heq_id_whiskerL₂ G γ).trans (heq_whiskerR_id₂ G γ).symm)).trans <|
              (heq_interInv_id_right G γ (G.id₁ a)).symm
            have hi2 : HEq (G.inter δ ((G.hom x x).id₁ (G.id₁ x)))
                           (G.interInv ((G.hom y y).id₁ (G.id₁ y)) δ) :=
              (heq_inter_id_right G δ (G.id₁ x)).trans <|
              (s2_id₂_heq ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
                ((G.comp₁_id u').trans (G.id_comp₁ u').symm)
                ((heq_whiskerR_id₂ G δ).trans (heq_id_whiskerL₂ G δ).symm)).trans <|
              (heq_interInv_id_left G (G.id₁ y) δ).symm
            have hs1 : HEq (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) γ)
                           (G.interTgt γ ((G.hom a a).id₁ (G.id₁ a))) := by
              rw [G.interSrc_id_left, G.interTgt_id_right]
              exact (heq_id_whiskerL₂ G γ).trans (heq_whiskerR_id₂ G γ).symm
            have ht1 : HEq (G.interTgt ((G.hom b b).id₁ (G.id₁ b)) γ)
                           (G.interSrc γ ((G.hom a a).id₁ (G.id₁ a))) := by
              rw [G.interTgt_id_left, G.interSrc_id_right]
              exact (heq_id_whiskerL₂ G γ).trans (heq_whiskerR_id₂ G γ).symm
            have hs2 : HEq (G.interSrc δ ((G.hom x x).id₁ (G.id₁ x)))
                           (G.interTgt ((G.hom y y).id₁ (G.id₁ y)) δ) := by
              rw [G.interSrc_id_right, G.interTgt_id_left]
              exact (heq_whiskerR_id₂ G δ).trans (heq_id_whiskerL₂ G δ).symm
            have ht2 : HEq (G.interTgt δ ((G.hom x x).id₁ (G.id₁ x)))
                           (G.interSrc ((G.hom y y).id₁ (G.id₁ y)) δ) := by
              rw [G.interTgt_id_right, G.interSrc_id_left]
              exact (heq_whiskerR_id₂ G δ).trans (heq_id_whiskerL₂ G δ).symm
            have hsrc1 : HEq ((GrayCategory.prod Γ G).interSrc id2_b γ_1)
                             ((GrayCategory.prod Γ G).interTgt γ_1 id2_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl hs1
            have htgt1 : HEq ((GrayCategory.prod Γ G).interTgt id2_b γ_1)
                             ((GrayCategory.prod Γ G).interSrc γ_1 id2_a) :=
              prod_hom₂_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ()) (α₁ := ()) (α₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl ht1
            have hi1_prod : HEq ((GrayCategory.prod Γ G).inter id2_b γ_1)
                                ((GrayCategory.prod Γ G).interInv γ_1 id2_a) :=
              prod_hom₃_heq (A := Γ) (B := G)
                (a₁ := ()) (a₂ := ()) (f₁ := ()) (f₁' := ()) (f₂ := ()) (f₂' := ())
                (α₁ := ()) (α₁' := ()) (α₂ := ()) (α₂' := ()) (Φ₁ := ()) (Φ₂ := ())
                rfl rfl
                ((G.id_comp₁ p).trans (G.comp₁_id p).symm)
                ((G.id_comp₁ p').trans (G.comp₁_id p').symm)
                HEq.rfl HEq.rfl hs1 ht1 HEq.rfl hi1
            have hfp : (GrayCategory.prod Γ G).comp₁ id_b p_1 = (GrayCategory.prod Γ G).comp₁ p_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p).trans (G.comp₁_id p).symm))
            have hfp' : (GrayCategory.prod Γ G).comp₁ id_b p'_1 = (GrayCategory.prod Γ G).comp₁ p'_1 id_a :=
              sigma_ext rfl (heq_of_eq ((G.id_comp₁ p').trans (G.comp₁_id p').symm))
            exact prod_hom₃_heq (A := GrayCategory.prod Γ G) (B := G)
              hfp hfp'
              ((G.comp₁_id u).trans (G.id_comp₁ u).symm)
              ((G.comp₁_id u').trans (G.id_comp₁ u').symm)
              hsrc1 htgt1 hs2 ht2 hi1_prod hi2 }),
       heq_of_eq (GrayMod.ext fun _ => rfl)⟩
    let α := lift2 NonDegeneracy.dirAlpha
    let β := lift2 NonDegeneracy.dirBeta
    SuperGray.sign (NonDegeneracy.dirOddComputad.superFunctor.map₃
      ((GrayCategory.prodSnd (GrayCategory.prod Γ G) G).map₃
        ((GrayHom.evalPt NonDegeneracy.DirObj.x0).map₃
          ((PullbackGray.snd (GrayHom.curry (StrictGrayFunctor.id (GrayCategory.prod Γ G)))
            ⟨GrayHom G B.total, GrayHom.postComp B.proj⟩).map₃
            (P.inter β α))))) = true :=
  NonDegeneracy.dirOdd_inter_sign

end TriDHTT
