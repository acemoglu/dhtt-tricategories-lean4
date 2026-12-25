/-
  TriDHTT — Yoneda Trihomomorphism Data (`yonedaTrihomData`)
  Part 2 of the Converse Gordon–Power–Street Coherence Theorem (`GPSTricategory ≃ GrayCategory`):
  - Transport & whiskering helpers for `(st T).hom a c`
  - `yonedaCompNat_naturality`, `yonedaCompNat_id`, `yonedaCompNat_comp`
  - `yonedaCompInv`, `yonedaCompAdjFwd`, `yonedaCompAdj` (`χ`)
  - `yonedaTrihomData : TrihomomorphismData T (GrayCategory.toGPSTricategory (st T))`

  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSCoherence

set_option autoImplicit false

namespace TriDHTT

section YonedaCompLaws

/-! ### Part 1: Transport & Whiskering Helpers -/

theorem s2_conj_transport_vcomp (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f g h : C.Hom a b} {f' g' h' : C.Hom a' b'}
    (hf : f' = s2TransportHom C ha hb f)
    (hg : g' = s2TransportHom C ha hb g)
    (hh : h' = s2TransportHom C ha hb h)
    (Ψ : C.Hom2 g h) (Φ : C.Hom2 f g) :
    C.vcomp
      (C.vcomp (C.eqToHom₂ hh.symm) (C.vcomp (s2TransportHom2 C ha hb Ψ) (C.eqToHom₂ hg)))
      (C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha hb Φ) (C.eqToHom₂ hf))) =
      C.vcomp (C.eqToHom₂ hh.symm)
        (C.vcomp (s2TransportHom2 C ha hb (C.vcomp Ψ Φ)) (C.eqToHom₂ hf)) := by
  cases ha; cases hb
  dsimp only [s2TransportHom, s2TransportHom2] at hf hg hh ⊢
  subst hf; subst hg; subst hh
  change C.vcomp (C.vcomp (C.id₂ h') (C.vcomp Ψ (C.id₂ g')))
                 (C.vcomp (C.id₂ g') (C.vcomp Φ (C.id₂ f'))) =
         C.vcomp (C.id₂ h') (C.vcomp (C.vcomp Ψ Φ) (C.id₂ f'))
  simp only [C.id_vcomp, C.vcomp_id]

theorem s2_conj_transport_hcomp (C : Strict2Cat) {a a' b b' c c' : C.Obj}
    (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    {g₁' g₂' : C.Hom b' c'} {f₁' f₂' : C.Hom a' b'}
    (hg₁ : g₁' = s2TransportHom C hb hc g₁) (hg₂ : g₂' = s2TransportHom C hb hc g₂)
    (hf₁ : f₁' = s2TransportHom C ha hb f₁) (hf₂ : f₂' = s2TransportHom C ha hb f₂)
    (Ψ : C.Hom2 g₁ g₂) (Φ : C.Hom2 f₁ f₂) :
    C.hcomp
      (C.vcomp (C.eqToHom₂ hg₂.symm) (C.vcomp (s2TransportHom2 C hb hc Ψ) (C.eqToHom₂ hg₁)))
      (C.vcomp (C.eqToHom₂ hf₂.symm) (C.vcomp (s2TransportHom2 C ha hb Φ) (C.eqToHom₂ hf₁))) =
      C.vcomp
        (C.eqToHom₂ (show C.comp₁ g₂' f₂' = s2TransportHom C ha hc (C.comp₁ g₂ f₂) by
          rw [hg₂, hf₂, s2TransportHom_comp₁]).symm)
        (C.vcomp (s2TransportHom2 C ha hc (C.hcomp Ψ Φ))
          (C.eqToHom₂ (show C.comp₁ g₁' f₁' = s2TransportHom C ha hc (C.comp₁ g₁ f₁) by
            rw [hg₁, hf₁, s2TransportHom_comp₁]))) := by
  cases ha; cases hb; cases hc
  dsimp only [s2TransportHom, s2TransportHom2] at hg₁ hg₂ hf₁ hf₂ ⊢
  subst hg₁; subst hg₂; subst hf₁; subst hf₂
  change C.hcomp (C.vcomp (C.id₂ g₂') (C.vcomp Ψ (C.id₂ g₁')))
                 (C.vcomp (C.id₂ f₂') (C.vcomp Φ (C.id₂ f₁'))) =
         C.vcomp (C.id₂ (C.comp₁ g₂' f₂')) (C.vcomp (C.hcomp Ψ Φ) (C.id₂ (C.comp₁ g₁' f₁')))
  simp only [C.id_vcomp, C.vcomp_id]

theorem s2_conj_transport_eq (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f g : C.Hom a b} {f' g' : C.Hom a' b'}
    (hf : f' = s2TransportHom C ha hb f) (hg : g' = s2TransportHom C ha hb g)
    {Φ₁ Φ₂ : C.Hom2 f g} (h : Φ₁ = Φ₂) :
    C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha hb Φ₁) (C.eqToHom₂ hf)) =
    C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha hb Φ₂) (C.eqToHom₂ hf)) := by
  rw [h]

theorem s2_conj_transport_id (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f : C.Hom a b} {f' : C.Hom a' b'}
    (hf : f' = s2TransportHom C ha hb f) :
    C.vcomp (C.eqToHom₂ hf.symm) (C.vcomp (s2TransportHom2 C ha hb (C.id₂ f)) (C.eqToHom₂ hf)) =
      C.id₂ f' := by
  cases ha; cases hb
  dsimp only [s2TransportHom, s2TransportHom2] at hf ⊢
  subst hf
  change C.vcomp (C.id₂ f') (C.vcomp (C.id₂ f') (C.id₂ f')) = C.id₂ f'
  simp only [C.id_vcomp]

theorem s2_conj_transport_trans (C : Strict2Cat) {a a' a'' b b' b'' : C.Obj}
    (ha₁ : a'' = a') (ha₂ : a' = a) (hb₁ : b'' = b') (hb₂ : b' = b)
    {f g : C.Hom a b} {f'' g'' : C.Hom a'' b''}
    (hf : f'' = s2TransportHom C ha₁ hb₁ (s2TransportHom C ha₂ hb₂ f))
    (hg : g'' = s2TransportHom C ha₁ hb₁ (s2TransportHom C ha₂ hb₂ g))
    (Φ : C.Hom2 f g) :
    C.vcomp (C.eqToHom₂ hg.symm)
      (C.vcomp (s2TransportHom2 C ha₁ hb₁ (s2TransportHom2 C ha₂ hb₂ Φ)) (C.eqToHom₂ hf)) =
    C.vcomp (C.eqToHom₂ (hg.trans (s2TransportHom_trans C ha₂ hb₂ ha₁ hb₁ g)).symm)
      (C.vcomp (s2TransportHom2 C (ha₁.trans ha₂) (hb₁.trans hb₂) Φ)
        (C.eqToHom₂ (hf.trans (s2TransportHom_trans C ha₂ hb₂ ha₁ hb₁ f)))) := by
  cases ha₁; cases ha₂; cases hb₁; cases hb₂
  rfl

theorem s2_vcomp_eqToHom₂_vcomp (C : Strict2Cat) {x y : C.Obj} {u v w z : C.Hom x y}
    (p : v = w) (q : u = v) (m : C.Hom2 z u) :
    C.vcomp (C.eqToHom₂ p) (C.vcomp (C.eqToHom₂ q) m) =
      C.vcomp (C.eqToHom₂ (q.trans p)) m := by
  rw [← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

theorem s2TransportHom2_of_eqToHom₁_symm (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f₁ f₂ : C.Hom a b} {g₁ g₂ : C.Hom a' b'}
    (Φ : C.Hom2 f₁ f₂) (Ψ : C.Hom2 g₁ g₂)
    (h₁ : C.comp₁ (C.eqToHom₁ hb) g₁ = C.comp₁ f₁ (C.eqToHom₁ ha))
    (h₂ : C.comp₁ (C.eqToHom₁ hb) g₂ = C.comp₁ f₂ (C.eqToHom₁ ha))
    (H : C.vcomp (C.eqToHom₂ h₂) (C.whiskerL (C.eqToHom₁ hb) Ψ) =
         C.vcomp (C.whiskerR Φ (C.eqToHom₁ ha)) (C.eqToHom₂ h₁)) :
    Φ = C.vcomp (C.eqToHom₂ (s2TransportHom_of_eqToHom₁_symm C ha hb h₂).symm)
          (C.vcomp (s2TransportHom2 C ha.symm hb.symm Ψ)
            (C.eqToHom₂ (s2TransportHom_of_eqToHom₁_symm C ha hb h₁))) := by
  cases ha; cases hb
  have h1' : f₁ = g₁ := s2TransportHom_of_eqToHom₁_symm C rfl rfl h₁
  have h2' : f₂ = g₂ := s2TransportHom_of_eqToHom₁_symm C rfl rfl h₂
  subst h1'; subst h2'
  have hL : ∀ {u v : C.Hom a b} (m : C.Hom2 u v),
      C.whiskerL (C.id₁ b) m =
        C.vcomp (C.eqToHom₂ (C.id_comp₁ v).symm) (C.vcomp m (C.eqToHom₂ (C.id_comp₁ u))) := by
    intro u v m
    have hnat := (Bicategory.ofStrict2Cat C).leftUnitor_natural m
    change C.vcomp m (C.eqToHom₂ (C.id_comp₁ u)) =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ v)) (C.whiskerL (C.id₁ b) m) at hnat
    have h' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ v).symm)) hnat.symm
    rw [← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
    exact h'
  have hR : ∀ {u v : C.Hom a b} (m : C.Hom2 u v),
      C.whiskerR m (C.id₁ a) =
        C.vcomp (C.eqToHom₂ (C.comp₁_id v).symm) (C.vcomp m (C.eqToHom₂ (C.comp₁_id u))) := by
    intro u v m
    have hnat := (Bicategory.ofStrict2Cat C).rightUnitor_natural m
    change C.vcomp m (C.eqToHom₂ (C.comp₁_id u)) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id v)) (C.whiskerR m (C.id₁ a)) at hnat
    have h' := congrArg (C.vcomp (C.eqToHom₂ (C.comp₁_id v).symm)) hnat.symm
    rw [← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
    exact h'
  have h₁' : C.comp₁ (C.id₁ b) f₁ = C.comp₁ f₁ (C.id₁ a) := h₁
  have h₂' : C.comp₁ (C.id₁ b) f₂ = C.comp₁ f₂ (C.id₁ a) := h₂
  have H0 : C.vcomp (C.eqToHom₂ h₂') (C.whiskerL (C.id₁ b) Ψ) =
            C.vcomp (C.whiskerR Φ (C.id₁ a)) (C.eqToHom₂ h₁') := H
  rw [hL Ψ, hR Φ] at H0
  have H' := congrArg (fun m => C.vcomp (C.eqToHom₂ (C.comp₁_id f₂))
      (C.vcomp m (C.eqToHom₂ (C.id_comp₁ f₁).symm))) H0
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_vcomp_eqToHom₂_vcomp] at H'
  change C.vcomp (C.id₂ f₂) (C.vcomp Ψ (C.id₂ f₁)) =
         C.vcomp (C.id₂ f₂) (C.vcomp Φ (C.id₂ f₁)) at H'
  rw [C.id_vcomp, C.vcomp_id, C.id_vcomp, C.vcomp_id] at H'
  change Φ = C.vcomp (C.id₂ f₂) (C.vcomp Ψ (C.id₂ f₁))
  rw [C.id_vcomp, C.vcomp_id]
  exact H'.symm

theorem gray_whiskerR₃_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} (Φ : G.Hom₃ β₁ β₂)
    {f₁ f₂ : G.Hom₁ a b} (hf : f₁ = f₂) :
    G.whiskerR₃ Φ f₁ =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (gray_whiskerR₂_eq G β₂ hf).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c) (congrArg (G.comp₁ g₁) hf) (congrArg (G.comp₁ g₂) hf)
            (G.whiskerR₃ Φ f₂))
          ((G.hom a c).eqToHom₂ (gray_whiskerR₂_eq G β₁ hf))) := by
  cases hf
  change G.whiskerR₃ Φ f₁ =
    (G.hom a c).vcomp ((G.hom a c).id₂ _) ((G.hom a c).vcomp (G.whiskerR₃ Φ f₁) ((G.hom a c).id₂ _))
  simp only [(G.hom a c).id_vcomp, (G.hom a c).vcomp_id]

theorem gray_whiskerL₂_transport (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₁' f₂ f₂' : G.Hom₁ a b}
    (h₁ : f₁' = f₁) (h₂ : f₂' = f₂) (α : G.Hom₂ f₁ f₂) :
    G.whiskerL₂ g (s2TransportHom (G.hom a b) h₁ h₂ α) =
      s2TransportHom (G.hom a c) (congrArg (G.comp₁ g) h₁) (congrArg (G.comp₁ g) h₂)
        (G.whiskerL₂ g α) := by
  cases h₁; cases h₂; rfl

theorem gray_whiskerL₃_conj (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₁' f₂ f₂' : G.Hom₁ a b}
    (h₁ : f₁' = f₁) (h₂ : f₂' = f₂)
    {α₁ α₂ : G.Hom₂ f₁ f₂} {α₁' α₂' : G.Hom₂ f₁' f₂'}
    (hα₁ : α₁' = s2TransportHom (G.hom a b) h₁ h₂ α₁)
    (hα₂ : α₂' = s2TransportHom (G.hom a b) h₁ h₂ α₂)
    (Φ : G.Hom₃ α₁ α₂) :
    G.whiskerL₃ g
      ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ hα₂.symm)
        ((G.hom a b).vcomp (s2TransportHom2 (G.hom a b) h₁ h₂ Φ)
          ((G.hom a b).eqToHom₂ hα₁))) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂
          ((congrArg (G.whiskerL₂ g) hα₂).trans (gray_whiskerL₂_transport G g h₁ h₂ α₂)).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c) (congrArg (G.comp₁ g) h₁) (congrArg (G.comp₁ g) h₂)
            (G.whiskerL₃ g Φ))
          ((G.hom a c).eqToHom₂
            ((congrArg (G.whiskerL₂ g) hα₁).trans (gray_whiskerL₂_transport G g h₁ h₂ α₁)))) := by
  cases h₁; cases h₂
  dsimp only [s2TransportHom, s2TransportHom2] at hα₁ hα₂ ⊢
  subst hα₁; subst hα₂
  change G.whiskerL₃ g
      ((G.hom a b).vcomp ((G.hom a b).id₂ α₂')
        ((G.hom a b).vcomp Φ ((G.hom a b).id₂ α₁'))) =
    (G.hom a c).vcomp ((G.hom a c).id₂ _)
      ((G.hom a c).vcomp (G.whiskerL₃ g Φ) ((G.hom a c).id₂ _))
  simp only [(G.hom a b).id_vcomp, (G.hom a b).vcomp_id,
             (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]


theorem gray_whiskerR₃_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} (Φ : G.Hom₃ β₁ β₂) (f : G.Hom₁ a b) :
    G.whiskerR₃ (G.whiskerR₃ Φ (G.id₁ b)) (G.comp₁ f (G.id₁ a)) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (gray_whiskerR₂_id_whiskerR₂ G β₂ f).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f (G.id₁ a)))).trans
                (G.assoc₁ g₁ f (G.id₁ a)).symm))
            ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f (G.id₁ a)))).trans
                (G.assoc₁ g₂ f (G.id₁ a)).symm))
            (G.whiskerR₃ (G.whiskerR₃ Φ f) (G.id₁ a)))
          ((G.hom a c).eqToHom₂ (gray_whiskerR₂_id_whiskerR₂ G β₁ f))) := by
  let C := G.hom a c
  have h1 := s2TransportHom2_of_eqToHom₁ C
    (G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.whiskerR₃ Φ (G.comp₁ (G.id₁ b) (G.comp₁ f (G.id₁ a))))
    (G.whiskerR₃ (G.whiskerR₃ Φ (G.id₁ b)) (G.comp₁ f (G.id₁ a)))
    (G.whiskerR_comp₂ β₁ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.whiskerR_comp₂ β₂ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.whiskerR_comp₃ Φ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
  have h2 := gray_whiskerR₃_eq G Φ (G.id_comp₁ (G.comp₁ f (G.id₁ a)))
  have h3 := s2TransportHom2_of_eqToHom₁_symm C
    (G.assoc₁ g₁ f (G.id₁ a)) (G.assoc₁ g₂ f (G.id₁ a))
    (G.whiskerR₃ Φ (G.comp₁ f (G.id₁ a)))
    (G.whiskerR₃ (G.whiskerR₃ Φ f) (G.id₁ a))
    (G.whiskerR_comp₂ β₁ f (G.id₁ a))
    (G.whiskerR_comp₂ β₂ f (G.id₁ a))
    (G.whiskerR_comp₃ Φ f (G.id₁ a))
  rw [h1, h2, h3]
  dsimp only [C]
  simp only [← s2TransportHom2_vcomp, s2TransportHom2_eqToHom₂, s2TransportHom2_trans,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_vcomp_eqToHom₂_vcomp]

theorem gray_whiskerL₃_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂} (Φ : G.Hom₃ α₁ α₂) :
    G.whiskerL₃ (G.comp₁ g (G.id₁ b)) (G.whiskerR₃ Φ (G.id₁ a)) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (gray_whiskerL₂_id_whiskerR₂ G g α₂).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
                (G.assoc₁ g f₁ (G.id₁ a)).symm))
            ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
                (G.assoc₁ g f₂ (G.id₁ a)).symm))
            (G.whiskerR₃ (G.whiskerL₃ g Φ) (G.id₁ a)))
          ((G.hom a c).eqToHom₂ (gray_whiskerL₂_id_whiskerR₂ G g α₁))) := by
  let C := G.hom a c
  have h1 := s2TransportHom2_of_eqToHom₁ C
    (G.assoc₁ g (G.id₁ b) (G.comp₁ f₁ (G.id₁ a)))
    (G.assoc₁ g (G.id₁ b) (G.comp₁ f₂ (G.id₁ a)))
    (G.whiskerL₃ g (G.whiskerL₃ (G.id₁ b) (G.whiskerR₃ Φ (G.id₁ a))))
    (G.whiskerL₃ (G.comp₁ g (G.id₁ b)) (G.whiskerR₃ Φ (G.id₁ a)))
    (G.comp_whiskerL₂ g (G.id₁ b) (G.whiskerR₂ α₁ (G.id₁ a)))
    (G.comp_whiskerL₂ g (G.id₁ b) (G.whiskerR₂ α₂ (G.id₁ a)))
    (G.comp_whiskerL₃ g (G.id₁ b) (G.whiskerR₃ Φ (G.id₁ a)))
  have h2_inner := s2TransportHom2_of_eqToHom₁ (G.hom a b)
    (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))
    (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))
    (G.whiskerR₃ Φ (G.id₁ a))
    (G.whiskerL₃ (G.id₁ b) (G.whiskerR₃ Φ (G.id₁ a)))
    (G.id_whiskerL₂ (G.whiskerR₂ α₁ (G.id₁ a)))
    (G.id_whiskerL₂ (G.whiskerR₂ α₂ (G.id₁ a)))
    (G.id_whiskerL₃ (G.whiskerR₃ Φ (G.id₁ a)))
  have h2 := (congrArg (G.whiskerL₃ g) h2_inner).trans
    (gray_whiskerL₃_conj G g
      (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))
      (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))
      (s2TransportHom_of_eqToHom₁ (G.hom a b) _ _ (G.id_whiskerL₂ (G.whiskerR₂ α₁ (G.id₁ a))))
      (s2TransportHom_of_eqToHom₁ (G.hom a b) _ _ (G.id_whiskerL₂ (G.whiskerR₂ α₂ (G.id₁ a))))
      (G.whiskerR₃ Φ (G.id₁ a)))
  have h3 := s2TransportHom2_of_eqToHom₁_symm C
    (G.assoc₁ g f₁ (G.id₁ a)) (G.assoc₁ g f₂ (G.id₁ a))
    (G.whiskerL₃ g (G.whiskerR₃ Φ (G.id₁ a)))
    (G.whiskerR₃ (G.whiskerL₃ g Φ) (G.id₁ a))
    (G.whisker_mid₂ g α₁ (G.id₁ a))
    (G.whisker_mid₂ g α₂ (G.id₁ a))
    (G.whisker_mid₃ g Φ (G.id₁ a))
  rw [h1, h2, h3]
  dsimp only [C]
  simp only [← s2TransportHom2_vcomp, s2TransportHom2_eqToHom₂, s2TransportHom2_trans,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_vcomp_eqToHom₂_vcomp]

theorem st_whiskerR₃_eq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {β₁ β₂ : (st T).Hom₂ q₁ q₂}
    (Φ : ((st T).hom b c).Hom2 β₁ β₂) (p : (st T).Hom₁ a b) :
    (st T).whiskerR₃ Φ p =
      s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c)
        (eval1G_comp_eq T q₁ p) (eval1G_comp_eq T q₂ p)
        ((diagramGray (gpsDiagData T)).whiskerR₃ Φ (eval1G T p)) := rfl

theorem st_whiskerL₃_eq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} {α₁ α₂ : (st T).Hom₂ p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 α₁ α₂) :
    (st T).whiskerL₃ q Φ =
      s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c)
        (eval1G_comp_eq T q p₁) (eval1G_comp_eq T q p₂)
        ((diagramGray (gpsDiagData T)).whiskerL₃ (eval1G T q) Φ) := rfl

theorem st_whiskerR₂_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₂).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerR (y₂ T β) (y₁ T f)) (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerR₂_val T (y₂_st T β) (.cons f .nil)).trans ?_
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g₁ .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g₂ .nil) (.cons f .nil)))
      (gray_whiskerR₂_id_whiskerR₂ G (y₂ T β) (y₁ T f))).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g₁ .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g₂ .nil) (.cons f .nil)) _)

theorem st_whiskerL₂_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f₂).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerL₂ (.cons g .nil) (y₂_st T α)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T g) (y₂ T α)) (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerL₂_val T (.cons g .nil) (y₂_st T α)).trans ?_
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g .nil) (.cons f₁ .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f₂ .nil)))
      (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g) (y₂ T α))).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g .nil) (.cons f₁ .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f₂ .nil)) _)

theorem s2TransportHom2_conj (C : Strict2Cat) {a a' a'' b b' b'' : C.Obj}
    (ha₁ : a'' = a') (ha₂ : a' = a) (hb₁ : b'' = b') (hb₂ : b' = b)
    (ha : a'' = a) (hb : b'' = b)
    {f g : C.Hom a b} {f' g' : C.Hom a' b'}
    (hf : f' = s2TransportHom C ha₂ hb₂ f) (hg : g' = s2TransportHom C ha₂ hb₂ g)
    (hf' : s2TransportHom C ha₁ hb₁ f' = s2TransportHom C ha hb f)
    (hg' : s2TransportHom C ha₁ hb₁ g' = s2TransportHom C ha hb g)
    (Φ : C.Hom2 f g) :
    s2TransportHom2 C ha₁ hb₁
      (C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha₂ hb₂ Φ) (C.eqToHom₂ hf))) =
    C.vcomp (C.eqToHom₂ hg'.symm)
      (C.vcomp (s2TransportHom2 C ha hb Φ) (C.eqToHom₂ hf')) := by
  cases ha₁; cases ha₂; cases hb₁; cases hb₂
  rfl

theorem st_whiskerR₃_of_conj (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {β₁ β₂ : (st T).Hom₂ q₁ q₂}
    (Φ : ((st T).hom b c).Hom2 β₁ β₂) (p : (st T).Hom₁ a b)
    {u₁ u₂ : (diagramGray (gpsDiagData T)).Hom₁ a c}
    (hu₁ : (diagramGray (gpsDiagData T)).comp₁ (eval1G T q₁) (eval1G T p) = u₁)
    (hu₂ : (diagramGray (gpsDiagData T)).comp₁ (eval1G T q₂) (eval1G T p) = u₂)
    (hv₁ : eval1G T ((st T).comp₁ q₁ p) = u₁)
    (hv₂ : eval1G T ((st T).comp₁ q₂ p) = u₂)
    {γ₁ γ₂ : (diagramGray (gpsDiagData T)).Hom₂ u₁ u₂}
    (hγ₁ : (diagramGray (gpsDiagData T)).whiskerR₂ β₁.1 (eval1G T p) =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ γ₁)
    (hγ₂ : (diagramGray (gpsDiagData T)).whiskerR₂ β₂.1 (eval1G T p) =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ γ₂)
    (hγ₁' : ((st T).whiskerR₂ β₁ p).1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ γ₁)
    (hγ₂' : ((st T).whiskerR₂ β₂ p).1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ γ₂)
    (Ψ : (diagramGray (gpsDiagData T)).Hom₃ γ₁ γ₂)
    (hG : (diagramGray (gpsDiagData T)).whiskerR₃ Φ (eval1G T p) =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₂.symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ Ψ)
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₁))) :
    (st T).whiskerR₃ Φ p =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₂'.symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ Ψ)
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₁')) := by
  let D := (diagramGray (gpsDiagData T)).hom a c
  exact (congrArg (s2TransportHom2 D (eval1G_comp_eq T q₁ p) (eval1G_comp_eq T q₂ p)) hG).trans
    (s2TransportHom2_conj D (eval1G_comp_eq T q₁ p) hu₁ (eval1G_comp_eq T q₂ p) hu₂ hv₁ hv₂
      hγ₁ hγ₂ hγ₁' hγ₂' Ψ)

theorem st_whiskerL₃_of_conj (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} {α₁ α₂ : (st T).Hom₂ p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    {u₁ u₂ : (diagramGray (gpsDiagData T)).Hom₁ a c}
    (hu₁ : (diagramGray (gpsDiagData T)).comp₁ (eval1G T q) (eval1G T p₁) = u₁)
    (hu₂ : (diagramGray (gpsDiagData T)).comp₁ (eval1G T q) (eval1G T p₂) = u₂)
    (hv₁ : eval1G T ((st T).comp₁ q p₁) = u₁)
    (hv₂ : eval1G T ((st T).comp₁ q p₂) = u₂)
    {γ₁ γ₂ : (diagramGray (gpsDiagData T)).Hom₂ u₁ u₂}
    (hγ₁ : (diagramGray (gpsDiagData T)).whiskerL₂ (eval1G T q) α₁.1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ γ₁)
    (hγ₂ : (diagramGray (gpsDiagData T)).whiskerL₂ (eval1G T q) α₂.1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ γ₂)
    (hγ₁' : ((st T).whiskerL₂ q α₁).1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ γ₁)
    (hγ₂' : ((st T).whiskerL₂ q α₂).1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ γ₂)
    (Ψ : (diagramGray (gpsDiagData T)).Hom₃ γ₁ γ₂)
    (hG : (diagramGray (gpsDiagData T)).whiskerL₃ (eval1G T q) Φ =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₂.symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) hu₁ hu₂ Ψ)
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₁))) :
    (st T).whiskerL₃ q Φ =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₂'.symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) hv₁ hv₂ Ψ)
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hγ₁')) := by
  let D := (diagramGray (gpsDiagData T)).hom a c
  exact (congrArg (s2TransportHom2 D (eval1G_comp_eq T q p₁) (eval1G_comp_eq T q p₂)) hG).trans
    (s2TransportHom2_conj D (eval1G_comp_eq T q p₁) hu₁ (eval1G_comp_eq T q p₂) hu₂ hv₁ hv₂
      hγ₁ hγ₂ hγ₁' hγ₂' Ψ)

theorem st_whiskerR₃_y₃ (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {β₁ β₂ : T.Hom₂ g₁ g₂}
    (Ψ : T.Hom₃ β₁ β₂) (f : T.Hom₁ a b) :
    (st T).whiskerR₃ (y₃_path T Ψ) (.cons f .nil) =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ (st_whiskerR₂_y₂_eq T β₂ f).symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c)
            (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
            (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
            (Diag3Cell.whiskerR (Diag3Cell.whiskerR (y₃ T Ψ) (y₁ T f)) (Diag1Cell.id (gpsDiagData T) a)))
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ (st_whiskerR₂_y₂_eq T β₁ f))) :=
  st_whiskerR₃_of_conj T (y₃_path T Ψ) (.cons f .nil) _ _
    (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    (gray_whiskerR₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₂ T β₁) (y₁ T f))
    (gray_whiskerR₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₂ T β₂) (y₁ T f))
    (st_whiskerR₂_y₂_eq T β₁ f) (st_whiskerR₂_y₂_eq T β₂ f)
    (Diag3Cell.whiskerR (Diag3Cell.whiskerR (y₃ T Ψ) (y₁ T f)) (Diag1Cell.id (gpsDiagData T) a))
    (gray_whiskerR₃_id_whiskerR₃ (diagramGray (gpsDiagData T)) (y₃ T Ψ) (y₁ T f))

theorem st_whiskerL₃_y₃ (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Φ : T.Hom₃ α₁ α₂) :
    (st T).whiskerL₃ (.cons g .nil) (y₃_path T Φ) =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ (st_whiskerL₂_y₂_eq T g α₂).symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c)
            (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
            (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
            (Diag3Cell.whiskerR (Diag3Cell.whiskerL (y₁ T g) (y₃ T Φ)) (Diag1Cell.id (gpsDiagData T) a)))
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ (st_whiskerL₂_y₂_eq T g α₁))) :=
  st_whiskerL₃_of_conj T (.cons g .nil) (y₃_path T Φ) _ _
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
    (gray_whiskerL₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₁ T g) (y₂ T α₁))
    (gray_whiskerL₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₁ T g) (y₂ T α₂))
    (st_whiskerL₂_y₂_eq T g α₁) (st_whiskerL₂_y₂_eq T g α₂)
    (Diag3Cell.whiskerR (Diag3Cell.whiskerL (y₁ T g) (y₃ T Φ)) (Diag1Cell.id (gpsDiagData T) a))
    (gray_whiskerL₃_id_whiskerR₃ (diagramGray (gpsDiagData T)) (y₁ T g) (y₃ T Φ))

theorem st_vcomp_conj (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {f g h : (st T).Hom₂ p q}
    (Ψ : ((st T).hom a b).Hom2 g h) (Φ : ((st T).hom a b).Hom2 f g)
    {u v : (diagramGray (gpsDiagData T)).Hom₁ a b}
    (hu : eval1G T p = u) (hv : eval1G T q = v)
    {f₀ g₀ h₀ : (diagramGray (gpsDiagData T)).Hom₂ u v}
    (hf : f.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hu hv f₀)
    (hg : g.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hu hv g₀)
    (hh : h.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hu hv h₀)
    (Ψ₀ : (diagramGray (gpsDiagData T)).Hom₃ g₀ h₀)
    (Φ₀ : (diagramGray (gpsDiagData T)).Hom₃ f₀ g₀)
    (hΨ : Ψ = ((diagramGray (gpsDiagData T)).hom a b).vcomp
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hh.symm)
      (((diagramGray (gpsDiagData T)).hom a b).vcomp
        (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a b) hu hv Ψ₀)
        (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hg)))
    (hΦ : Φ = ((diagramGray (gpsDiagData T)).hom a b).vcomp
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hg.symm)
      (((diagramGray (gpsDiagData T)).hom a b).vcomp
        (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a b) hu hv Φ₀)
        (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hf))) :
    ((st T).hom a b).vcomp Ψ Φ =
      ((diagramGray (gpsDiagData T)).hom a b).vcomp
        (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hh.symm)
        (((diagramGray (gpsDiagData T)).hom a b).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a b) hu hv
            (((diagramGray (gpsDiagData T)).hom a b).vcomp Ψ₀ Φ₀))
          (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hf)) := by
  refine (st_vcomp_eq T Ψ Φ).trans ?_
  rw [hΨ, hΦ]
  exact s2_conj_transport_vcomp ((diagramGray (gpsDiagData T)).hom a b) hu hv hf hg hh Ψ₀ Φ₀

/-! ### Part 2: `yonedaCompNat_naturality` -/

abbrev lift1 (C : Bicategory) {a b : C.Obj} {f g : C.Hom a b} (α : C.Hom2 f g) :
    (strictifyBicat C).Hom2 (.cons f .nil) (.cons g .nil) :=
  C.hcomp α (C.id₂ (C.id₁ a))

theorem gpsComp2Split_natural (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {γ₁ γ₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ γ₁ γ₂) :
    (T.hom a c).vcomp (gpsComp2Split T β₂ γ₂) (T.comp₃ Ψ Φ) =
    (T.hom a c).vcomp
      ((T.hom a c).hcomp
        (T.comp₃ Ψ ((T.hom a b).id₂ (T.id₂ f₂)))
        (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) Φ))
      (gpsComp2Split T β₁ γ₁) := by
  let B := T.hom a c
  dsimp only [gpsComp2Split]
  have hNat1 :
      B.vcomp (T.comp₃ ((T.hom b c).rightUnitorInv β₂) ((T.hom a b).leftUnitorInv γ₂))
        (T.comp₃ Ψ Φ) =
      B.vcomp
        (T.comp₃
          ((T.hom b c).hcomp Ψ ((T.hom b c).id₂ (T.id₂ g₁)))
          ((T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f₂)) Φ))
        (T.comp₃ ((T.hom b c).rightUnitorInv β₁) ((T.hom a b).leftUnitorInv γ₁)) := by
    have hL := ((T.comp a b c).map_vcomp
      (a := (g₁, f₁)) (b := (g₂, f₂))
      (f := (β₁, γ₁)) (g := (β₂, γ₂))
      (h := ((T.hom b c).comp₁ β₂ (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ₂))
      ((T.hom b c).rightUnitorInv β₂, (T.hom a b).leftUnitorInv γ₂)
      (Ψ, Φ)).symm
    have hR := ((T.comp a b c).map_vcomp
      (a := (g₁, f₁)) (b := (g₂, f₂))
      (f := (β₁, γ₁))
      (g := ((T.hom b c).comp₁ β₁ (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ₁))
      (h := ((T.hom b c).comp₁ β₂ (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ₂))
      ((T.hom b c).hcomp Ψ ((T.hom b c).id₂ (T.id₂ g₁)),
        (T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f₂)) Φ)
      ((T.hom b c).rightUnitorInv β₁, (T.hom a b).leftUnitorInv γ₁)).symm
    dsimp only [Bicategory.prod] at hL hR
    rw [hL, hR]
    have hru := (T.hom b c).rightUnitorInv_natural Ψ
    have hlu := (T.hom a b).leftUnitorInv_natural Φ
    rw [hru, hlu]
  have hNat2 := (T.comp a b c).mapCompInv_natural
    (a := (g₁, f₁)) (b := (g₁, f₂)) (c := (g₂, f₂))
    ((Ψ, (T.hom a b).id₂ (T.id₂ f₂)) : ((T.hom b c).prod (T.hom a b)).Hom2 (β₁, T.id₂ f₂) (β₂, T.id₂ f₂))
    (((T.hom b c).id₂ (T.id₂ g₁), Φ) : ((T.hom b c).prod (T.hom a b)).Hom2 (T.id₂ g₁, γ₁) (T.id₂ g₁, γ₂))
  dsimp only [Bicategory.prod] at hNat2
  rw [B.vcomp_assoc, hNat1, ← B.vcomp_assoc, ← hNat2, B.vcomp_assoc]

theorem strictifyBicat_hcomp_cons1_left (C : Bicategory) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} {p₁ p₂ : BicatPath1 C a b}
    (β : C.Hom2 g₁ g₂) (Φ : (strictifyBicat C).Hom2 p₁ p₂) :
    (strictifyBicat C).hcomp (lift1 C β) Φ = C.hcomp β Φ := by
  change C.vcomp
    (C.vcomp (C.hcomp (C.id₂ g₂) (C.leftUnitorHom p₂.eval₁))
      (C.assocHom g₂ (C.id₁ b) p₂.eval₁))
    (C.vcomp (C.hcomp (C.hcomp β (C.id₂ (C.id₁ b))) Φ)
      (C.vcomp (C.assocInv g₁ (C.id₁ b) p₁.eval₁)
        (C.hcomp (C.id₂ g₁) (C.leftUnitorInv p₁.eval₁)))) = C.hcomp β Φ
  rw [C.vcomp_assoc,
      ← C.vcomp_assoc (C.assocHom g₂ (C.id₁ b) p₂.eval₁),
      ← C.assoc_natural β (C.id₂ (C.id₁ b)) Φ,
      C.vcomp_assoc (C.hcomp β _),
      ← C.vcomp_assoc (C.assocHom g₁ _ _), C.assoc_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc, C.interchange, C.id_vcomp,
      ← C.leftUnitor_natural Φ, C.interchange, C.vcomp_id,
      C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id]

theorem lift23_natural (C : Bicategory) {a b c d e : C.Obj}
    {h₁ h₂ : C.Hom c e} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    {k₁ k₂ : C.Hom d e} {u₁ u₂ : C.Hom a d}
    (γ : C.Hom2 k₁ k₂) (α : C.Hom2 u₁ u₂)
    (γ₁ : C.Hom2 h₁ h₂) (β₁ : C.Hom2 g₁ g₂) (α₁ : C.Hom2 f₁ f₂)
    (Φ₁ : C.Hom2 (C.comp₁ k₁ u₁) (C.comp₁ h₁ (C.comp₁ g₁ f₁)))
    (Φ₂ : C.Hom2 (C.comp₁ k₂ u₂) (C.comp₁ h₂ (C.comp₁ g₂ f₂)))
    (hNat : C.vcomp Φ₂ (C.hcomp γ α) =
            C.vcomp (C.hcomp γ₁ (C.hcomp β₁ α₁)) Φ₁) :
    (strictifyBicat C).vcomp (lift23 C Φ₂)
      ((strictifyBicat C).hcomp (lift1 C γ) (lift1 C α)) =
    (strictifyBicat C).vcomp
      ((strictifyBicat C).hcomp (lift1 C γ₁)
        ((strictifyBicat C).hcomp (lift1 C β₁) (lift1 C α₁)))
      (lift23 C Φ₁) := by
  rw [strictifyBicat_hcomp_cons1_left, strictifyBicat_hcomp_cons1_left,
      strictifyBicat_hcomp_cons1_left]
  change C.vcomp
    (C.vcomp (r3Inv C h₂ g₂ f₂) (C.vcomp Φ₂ (r2Hom C k₂ u₂)))
    (C.hcomp γ (C.hcomp α (C.id₂ (C.id₁ a)))) =
  C.vcomp
    (C.hcomp γ₁ (C.hcomp β₁ (C.hcomp α₁ (C.id₂ (C.id₁ a)))))
    (C.vcomp (r3Inv C h₁ g₁ f₁) (C.vcomp Φ₁ (r2Hom C k₁ u₁)))
  have hR_ru :
      C.vcomp (r2Hom C k₂ u₂) (C.hcomp γ (C.hcomp α (C.id₂ (C.id₁ a)))) =
      C.vcomp (C.hcomp γ α) (r2Hom C k₁ u₁) := by
    dsimp only [r2Hom]
    rw [C.interchange, C.id_vcomp, ← C.rightUnitor_natural α,
        ← C.vcomp_id γ, ← C.interchange, C.vcomp_id]
  have hL_ru :
      C.vcomp (C.hcomp γ₁ (C.hcomp β₁ (C.hcomp α₁ (C.id₂ (C.id₁ a)))))
        (r3Inv C h₁ g₁ f₁) =
      C.vcomp (r3Inv C h₂ g₂ f₂) (C.hcomp γ₁ (C.hcomp β₁ α₁)) := by
    dsimp only [r3Inv]
    rw [C.interchange, C.vcomp_id, C.interchange, C.vcomp_id,
        C.rightUnitorInv_natural α₁,
        ← C.id_vcomp β₁, ← C.interchange,
        ← C.id_vcomp γ₁, ← C.interchange, C.id_vcomp, C.id_vcomp]
  rw [C.vcomp_assoc, C.vcomp_assoc Φ₂, hR_ru, ← C.vcomp_assoc Φ₂, hNat,
      ← C.vcomp_assoc (r3Inv C h₂ g₂ f₂), ← C.vcomp_assoc (r3Inv C h₂ g₂ f₂),
      ← hL_ru, C.vcomp_assoc, C.vcomp_assoc]

theorem yonedaCompNatBicat_naturality (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) (x : T.Hom₁ z a) :
    (T.hom z c).vcomp (yonedaCompNatBicat T z β₂ α₂ x)
      ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ g₂ f₂ x))
        (T.comp₃ (T.comp₃ Ψ Φ) ((T.hom z a).id₂ (T.id₂ x)))) =
    (T.hom z c).vcomp
      ((T.hom z c).hcomp
        (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))))
        ((T.hom z c).hcomp
          (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x))))
          ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x))))
      (yonedaCompNatBicat T z β₁ α₁ x) := by
  let B := T.hom z c
  dsimp only [yonedaCompNatBicat]
  have hAssocNat := (T.assoc z a b c).toFun.nat_naturality
    (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x))
    (f₁ := ((β₁, α₁), T.id₂ x)) (f₂ := ((β₂, α₂), T.id₂ x))
    ((Ψ, Φ), (T.hom z a).id₂ (T.id₂ x))
  dsimp only [Pseudofunctor.comp, Bicategory.prod] at hAssocNat
  have hSplit := gpsComp2Split_natural T Ψ (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))
  have hI :
      B.hcomp
        (B.vcomp (gpsComp2Split T β₂ (T.comp₂ α₂ (T.id₂ x)))
          (T.comp₃ Ψ (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))))
        (B.id₂ (T.assoc₂ g₁ f₁ x)) =
      B.vcomp
        (B.hcomp (gpsComp2Split T β₂ (T.comp₂ α₂ (T.id₂ x))) (B.id₂ (T.assoc₂ g₁ f₁ x)))
        (B.hcomp (T.comp₃ Ψ (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))) (B.id₂ (T.assoc₂ g₁ f₁ x))) := by
    rw [B.interchange, B.id_vcomp]
  have hI2 :
      B.hcomp
        (B.vcomp
          (B.hcomp (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))))
            (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))))
          (gpsComp2Split T β₁ (T.comp₂ α₁ (T.id₂ x))))
        (B.id₂ (T.assoc₂ g₁ f₁ x)) =
      B.vcomp
        (B.hcomp
          (B.hcomp (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))))
            (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))))
          (B.id₂ (T.assoc₂ g₁ f₁ x)))
        (B.hcomp (gpsComp2Split T β₁ (T.comp₂ α₁ (T.id₂ x))) (B.id₂ (T.assoc₂ g₁ f₁ x))) := by
    rw [B.interchange, B.id_vcomp]
  have hAN : B.vcomp ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β₂, α₂), T.id₂ x))
        (B.hcomp (B.id₂ (T.assoc₂ g₂ f₂ x)) (T.comp₃ (T.comp₃ Ψ Φ) ((T.hom z a).id₂ (T.id₂ x)))) =
      B.vcomp (B.hcomp (T.comp₃ Ψ (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))) (B.id₂ (T.assoc₂ g₁ f₁ x)))
        ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β₁, α₁), T.id₂ x)) :=
    hAssocNat.symm
  rw [B.vcomp_assoc, B.vcomp_assoc, hAN,
      ← B.vcomp_assoc (B.hcomp (gpsComp2Split T β₂ _) _), ← hI, hSplit, hI2,
      B.vcomp_assoc (B.hcomp (B.hcomp _ _) _),
      ← B.vcomp_assoc (B.assocHom _ _ _) (B.hcomp (B.hcomp _ _) _),
      ← B.assoc_natural
        (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))))
        (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x))))
        (B.id₂ (T.assoc₂ g₁ f₁ x)),
      B.vcomp_assoc]

theorem strictifyMap_hom2_single {B C : Bicategory} (P : Pseudofunctor B C)
    {a b : B.Obj} {f g : B.Hom a b} (Φ : B.Hom2 f g) :
    (strictifyMap P).mapHom2 (lift1 B Φ) = lift1 C (P.mapHom2 Φ) := by
  change C.vcomp
    (C.vcomp (C.hcomp (C.id₂ (P.mapHom g)) (P.mapIdInv a)) (P.mapCompInv g (B.id₁ a)))
    (C.vcomp (P.mapHom2 (B.hcomp Φ (B.id₂ (B.id₁ a))))
      (C.vcomp (P.mapCompHom f (B.id₁ a)) (C.hcomp (C.id₂ (P.mapHom f)) (P.mapIdHom a)))) =
    C.hcomp (P.mapHom2 Φ) (C.id₂ (C.id₁ (P.mapObj a)))
  rw [C.vcomp_assoc,
      ← C.vcomp_assoc (P.mapCompInv g (B.id₁ a)),
      ← P.mapCompInv_natural Φ (B.id₂ (B.id₁ a)),
      C.vcomp_assoc (C.hcomp (P.mapHom2 Φ) _),
      ← C.vcomp_assoc (P.mapCompInv f (B.id₁ a)), P.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc, C.interchange, C.id_vcomp,
      P.map_id₂, C.interchange, C.vcomp_id, C.vcomp_id, P.mapId_inv_hom]

theorem yonedaCompNatRaw_naturality (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    Diag3Cell.vcomp (yonedaCompNatRaw T β₂ α₂)
      (Diag3Cell.hcomp (Diag3Cell.id (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))) =
    Diag3Cell.vcomp
      (Diag3Cell.hcomp
        (Diag3Cell.hcomp (Diag3Cell.whiskerR (y₃ T Ψ) (y₁ T f₂))
          (Diag3Cell.whiskerL (y₁ T g₁) (y₃ T Φ)))
        (Diag3Cell.id (binCompRaw T g₁ f₁)))
      (yonedaCompNatRaw T β₁ α₁) := by
  refine Diag3Cell.ext fun (z : T.Obj) => Strict2Mod.ext fun (x : T.Hom₁ z a) => ?_
  have hN := yonedaCompNatBicat_naturality T z Ψ Φ x
  have hL := lift23_natural (T.hom z c)
    ((T.hom z c).id₂ (T.assoc₂ g₂ f₂ x))
    (T.comp₃ (T.comp₃ Ψ Φ) ((T.hom z a).id₂ (T.id₂ x)))
    (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))))
    (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x))))
    ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x))
    (yonedaCompNatBicat T z β₁ α₁ x)
    (yonedaCompNatBicat T z β₂ α₂ x)
    hN
  have hR_id :
      lift1 (T.hom z c) ((T.hom z c).id₂ (T.assoc₂ g₂ f₂ x)) =
        (strictifyBicat (T.hom z c)).id₂ ((binCompRaw T g₂ f₂).app z |>.app x) := by
    change (T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ g₂ f₂ x))
      ((T.hom z c).id₂ ((T.hom z c).id₁ _)) = _
    exact (T.hom z c).hcomp_id _ _
  have hL_id :
      lift1 (T.hom z c) ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x)) =
        (strictifyBicat (T.hom z c)).id₂ ((binCompRaw T g₁ f₁).app z |>.app x) := by
    change (T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x))
      ((T.hom z c).id₂ ((T.hom z c).id₁ _)) = _
    exact (T.hom z c).hcomp_id _ _
  have hWhiskL :
      ((Diag3Cell.whiskerL (y₁ T g₁) (y₃ T Φ)).app z).app x =
        lift1 (T.hom z c) (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁))
          (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))) := by
    change (strictifyMap (gpsCompL T z b c g₁)).mapHom2
      (lift1 (T.hom z b) (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))) = _
    exact strictifyMap_hom2_single (gpsCompL T z b c g₁)
      (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))
  have hAssocH :
      (strictifyBicat (T.hom z c)).hcomp
        ((strictifyBicat (T.hom z c)).hcomp
          (lift1 (T.hom z c) (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x)))))
          (lift1 (T.hom z c) (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁))
            (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x))))))
        (lift1 (T.hom z c) ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x))) =
      (strictifyBicat (T.hom z c)).hcomp
        (lift1 (T.hom z c) (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x)))))
        ((strictifyBicat (T.hom z c)).hcomp
          (lift1 (T.hom z c) (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁))
            (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))))
          (lift1 (T.hom z c) ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x)))) := by
    have ha := (strictifyBicat (T.hom z c)).hcomp_assoc
      (lift1 (T.hom z c) (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x)))))
      (lift1 (T.hom z c) (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁))
        (T.comp₃ Φ ((T.hom z a).id₂ (T.id₂ x)))))
      (lift1 (T.hom z c) ((T.hom z c).id₂ (T.assoc₂ g₁ f₁ x)))
    change (strictifyBicat (T.hom z c)).vcomp ((strictifyBicat (T.hom z c)).id₂ _) _ =
      (strictifyBicat (T.hom z c)).vcomp _ ((strictifyBicat (T.hom z c)).id₂ _) at ha
    rw [(strictifyBicat (T.hom z c)).id_vcomp, (strictifyBicat (T.hom z c)).vcomp_id] at ha
    exact ha
  change (strictifyBicat (T.hom z c)).vcomp
    (lift23 (T.hom z c) (yonedaCompNatBicat T z β₂ α₂ x))
    ((strictifyBicat (T.hom z c)).hcomp
      ((strictifyBicat (T.hom z c)).id₂ ((binCompRaw T g₂ f₂).app z |>.app x))
      (lift1 (T.hom z c) (T.comp₃ (T.comp₃ Ψ Φ) ((T.hom z a).id₂ (T.id₂ x))))) =
    (strictifyBicat (T.hom z c)).vcomp
      ((strictifyBicat (T.hom z c)).hcomp
        ((strictifyBicat (T.hom z c)).hcomp
          (lift1 (T.hom z c) (T.comp₃ Ψ ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x)))))
          (((Diag3Cell.whiskerL (y₁ T g₁) (y₃ T Φ)).app z).app x))
        ((strictifyBicat (T.hom z c)).id₂ ((binCompRaw T g₁ f₁).app z |>.app x)))
      (lift23 (T.hom z c) (yonedaCompNatBicat T z β₁ α₁ x))
  exact (congrArg (fun m => (strictifyBicat (T.hom z c)).vcomp
      (lift23 (T.hom z c) (yonedaCompNatBicat T z β₂ α₂ x))
      ((strictifyBicat (T.hom z c)).hcomp m
        (lift1 (T.hom z c) (T.comp₃ (T.comp₃ Ψ Φ) ((T.hom z a).id₂ (T.id₂ x)))))) hR_id.symm).trans
    (hL.trans (congrArg (fun m => (strictifyBicat (T.hom z c)).vcomp m
      (lift23 (T.hom z c) (yonedaCompNatBicat T z β₁ α₁ x)))
      (hAssocH.symm.trans (congr (congrArg (strictifyBicat (T.hom z c)).hcomp
        (congrArg ((strictifyBicat (T.hom z c)).hcomp _) hWhiskL.symm)) hL_id))))

theorem s2_conj_transport_hcomp_whiskerR (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (f : G.Hom₁ a b)
    {p₁ p₂ p₃ : G.Hom₁ a c}
    (h₁ : p₁ = G.comp₁ g₁ f) (h₂ : p₂ = G.comp₁ g₂ f) (h₃ : p₃ = G.comp₁ g₃ f)
    {β₁ β₂ : G.Hom₂ g₂ g₃} {α₁ α₂ : G.Hom₂ g₁ g₂}
    {β₁' β₂' : G.Hom₂ p₂ p₃} {α₁' α₂' : G.Hom₂ p₁ p₂}
    (hβ₁ : β₁' = s2TransportHom (G.hom a c) h₂ h₃ (G.whiskerR₂ β₁ f))
    (hβ₂ : β₂' = s2TransportHom (G.hom a c) h₂ h₃ (G.whiskerR₂ β₂ f))
    (hα₁ : α₁' = s2TransportHom (G.hom a c) h₁ h₂ (G.whiskerR₂ α₁ f))
    (hα₂ : α₂' = s2TransportHom (G.hom a c) h₁ h₂ (G.whiskerR₂ α₂ f))
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂)
    (heq₁ : (G.hom a c).comp₁ β₁' α₁' =
      s2TransportHom (G.hom a c) h₁ h₃ (G.whiskerR₂ ((G.hom b c).comp₁ β₁ α₁) f))
    (heq₂ : (G.hom a c).comp₁ β₂' α₂' =
      s2TransportHom (G.hom a c) h₁ h₃ (G.whiskerR₂ ((G.hom b c).comp₁ β₂ α₂) f)) :
    (G.hom a c).hcomp
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hβ₂.symm)
        ((G.hom a c).vcomp (s2TransportHom2 (G.hom a c) h₂ h₃ (G.whiskerR₃ Ψ f))
          ((G.hom a c).eqToHom₂ hβ₁)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hα₂.symm)
        ((G.hom a c).vcomp (s2TransportHom2 (G.hom a c) h₁ h₂ (G.whiskerR₃ Φ f))
          ((G.hom a c).eqToHom₂ hα₁))) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ heq₂.symm)
      ((G.hom a c).vcomp (s2TransportHom2 (G.hom a c) h₁ h₃
          (G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f))
        ((G.hom a c).eqToHom₂ heq₁)) := by
  cases h₁; cases h₂; cases h₃
  dsimp only [s2TransportHom, s2TransportHom2] at hβ₁ hβ₂ hα₁ hα₂ heq₁ heq₂ ⊢
  subst hβ₁; subst hβ₂; subst hα₁; subst hα₂
  let D := G.hom a c
  have h := G.whiskerR₃_hcomp Ψ Φ f
  have h' := congrArg (fun m => D.vcomp m (D.eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f).symm)) h
  rw [D.vcomp_assoc, D.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_cancel_right, D.vcomp_id] at h'
  change D.hcomp (D.vcomp (D.id₂ _) (D.vcomp (G.whiskerR₃ Ψ f) (D.id₂ _)))
                 (D.vcomp (D.id₂ _) (D.vcomp (G.whiskerR₃ Φ f) (D.id₂ _))) =
         D.vcomp (D.eqToHom₂ heq₂.symm)
           (D.vcomp (G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f) (D.eqToHom₂ heq₁))
  rw [D.id_vcomp, D.vcomp_id, D.id_vcomp, D.vcomp_id]
  exact h'.symm

theorem st_hcomp_conj_whiskerR (T : GPSTricategory) {a b c : T.Obj}
    {p₁ p₂ p₃ : (st T).Hom₁ a c}
    {β₁' β₂' : (st T).Hom₂ p₂ p₃} {α₁' α₂' : (st T).Hom₂ p₁ p₂}
    (Ψ' : ((st T).hom a c).Hom2 β₁' β₂') (Φ' : ((st T).hom a c).Hom2 α₁' α₂')
    {g₁ g₂ g₃ : (diagramGray (gpsDiagData T)).Hom₁ b c} (f : (diagramGray (gpsDiagData T)).Hom₁ a b)
    (h₁ : eval1G T p₁ = (diagramGray (gpsDiagData T)).comp₁ g₁ f)
    (h₂ : eval1G T p₂ = (diagramGray (gpsDiagData T)).comp₁ g₂ f)
    (h₃ : eval1G T p₃ = (diagramGray (gpsDiagData T)).comp₁ g₃ f)
    {β₁ β₂ : (diagramGray (gpsDiagData T)).Hom₂ g₂ g₃}
    {α₁ α₂ : (diagramGray (gpsDiagData T)).Hom₂ g₁ g₂}
    (hβ₁ : β₁'.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₂ h₃
      ((diagramGray (gpsDiagData T)).whiskerR₂ β₁ f))
    (hβ₂ : β₂'.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₂ h₃
      ((diagramGray (gpsDiagData T)).whiskerR₂ β₂ f))
    (hα₁ : α₁'.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₁ h₂
      ((diagramGray (gpsDiagData T)).whiskerR₂ α₁ f))
    (hα₂ : α₂'.1 = s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₁ h₂
      ((diagramGray (gpsDiagData T)).whiskerR₂ α₂ f))
    (Ψ : (diagramGray (gpsDiagData T)).Hom₃ β₁ β₂)
    (Φ : (diagramGray (gpsDiagData T)).Hom₃ α₁ α₂)
    (hΨ : Ψ' = ((diagramGray (gpsDiagData T)).hom a c).vcomp
      (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hβ₂.symm)
      (((diagramGray (gpsDiagData T)).hom a c).vcomp
        (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) h₂ h₃
          ((diagramGray (gpsDiagData T)).whiskerR₃ Ψ f))
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hβ₁)))
    (hΦ : Φ' = ((diagramGray (gpsDiagData T)).hom a c).vcomp
      (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hα₂.symm)
      (((diagramGray (gpsDiagData T)).hom a c).vcomp
        (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) h₁ h₂
          ((diagramGray (gpsDiagData T)).whiskerR₃ Φ f))
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ hα₁)))
    (heq₁ : (((st T).hom a c).comp₁ β₁' α₁').1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₁ h₃
        ((diagramGray (gpsDiagData T)).whiskerR₂ (((diagramGray (gpsDiagData T)).hom b c).comp₁ β₁ α₁) f))
    (heq₂ : (((st T).hom a c).comp₁ β₂' α₂').1 =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) h₁ h₃
        ((diagramGray (gpsDiagData T)).whiskerR₂ (((diagramGray (gpsDiagData T)).hom b c).comp₁ β₂ α₂) f)) :
    ((st T).hom a c).hcomp Ψ' Φ' =
      ((diagramGray (gpsDiagData T)).hom a c).vcomp
        (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ heq₂.symm)
        (((diagramGray (gpsDiagData T)).hom a c).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a c) h₁ h₃
            ((diagramGray (gpsDiagData T)).whiskerR₃
              (((diagramGray (gpsDiagData T)).hom b c).hcomp Ψ Φ) f))
          (((diagramGray (gpsDiagData T)).hom a c).eqToHom₂ heq₁)) := by
  refine (st_hcomp_eq T Ψ' Φ').trans ?_
  rw [hΨ, hΦ]
  exact s2_conj_transport_hcomp_whiskerR (diagramGray (gpsDiagData T)) f h₁ h₂ h₃
    hβ₁ hβ₂ hα₁ hα₂ Ψ Φ heq₁ heq₂

theorem yonedaCompNatHom_eq_G (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    yonedaCompNatHom T β α =
      D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T β α).symm)
        (D.vcomp
          (s2TransportHom2 D rfl
            (G.assoc₁ (y₁ T g₂) (y₁ T f₂) (G.id₁ a)).symm
            (G.whiskerR₃ (yonedaCompNatRaw T β α) (G.id₁ a)))
          (D.eqToHom₂ (yonedaComp_src_eq T β α))) := rfl

private theorem yonedaCompNat_nat_lhs (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    D.vcomp (yonedaCompNatHom T β₂ α₂)
      (D.hcomp (D.id₂ (stBinCompTo T g₂ f₂).1) (y₃_path T (T.comp₃ Ψ Φ))) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T β₂ α₂).symm)
      (D.vcomp
        (s2TransportHom2 D rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm
          (G.whiskerR₃
            (D.vcomp (yonedaCompNatRaw T β₂ α₂)
              (D.hcomp (D.id₂ (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))))
            id_a))
        (D.eqToHom₂ (yonedaComp_src_eq T β₁ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  have hAssoc := G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a
  have hBin2 : (stBinCompTo T g₂ f₂).1 =
      s2TransportHom D rfl hAssoc.symm (G.whiskerR₂ (binCompRaw T g₂ f₂) id_a) := rfl
  have hIdR :
      D.id₂ (stBinCompTo T g₂ f₂).1 =
        D.vcomp (D.eqToHom₂ hBin2.symm)
          (D.vcomp (s2TransportHom2 D rfl hAssoc.symm
              (G.whiskerR₃ (D.id₂ (binCompRaw T g₂ f₂)) id_a))
            (D.eqToHom₂ hBin2)) :=
    (s2_conj_transport_id D rfl hAssoc.symm hBin2).symm.trans
      (s2_conj_transport_eq D rfl hAssoc.symm hBin2 hBin2 (G.whiskerR₃_id (binCompRaw T g₂ f₂) id_a).symm)
  have hY3 :
      y₃_path T (T.comp₃ Ψ Φ) =
        D.vcomp (D.eqToHom₂ (rfl : (y₂_st T (T.comp₂ β₂ α₂)).1 =
            s2TransportHom D rfl rfl (G.whiskerR₂ (y₂ T (T.comp₂ β₂ α₂)) id_a)).symm)
          (D.vcomp (s2TransportHom2 D rfl rfl (G.whiskerR₃ (y₃ T (T.comp₃ Ψ Φ)) id_a))
            (D.eqToHom₂ (rfl : (y₂_st T (T.comp₂ β₁ α₁)).1 =
              s2TransportHom D rfl rfl (G.whiskerR₂ (y₂ T (T.comp₂ β₁ α₁)) id_a)))) :=
    ((D.id_vcomp _).trans (D.vcomp_id _)).symm
  have hLHS_h :
      D.hcomp (D.id₂ (stBinCompTo T g₂ f₂).1) (y₃_path T (T.comp₃ Ψ Φ)) =
      D.vcomp (D.eqToHom₂ (yonedaComp_src_eq T β₂ α₂).symm)
        (D.vcomp
          (s2TransportHom2 D rfl hAssoc.symm
            (G.whiskerR₃ (D.hcomp (D.id₂ (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))) id_a))
          (D.eqToHom₂ (yonedaComp_src_eq T β₁ α₁))) :=
    (congr (congrArg D.hcomp hIdR) hY3).trans
      (s2_conj_transport_hcomp_whiskerR G id_a rfl rfl hAssoc.symm hBin2 hBin2 rfl rfl
        (D.id₂ (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))
        (yonedaComp_src_eq T β₁ α₁) (yonedaComp_src_eq T β₂ α₂))
  exact (congr (congrArg D.vcomp (yonedaCompNatHom_eq_G T β₂ α₂)) hLHS_h).trans
    ((s2_conj_transport_vcomp D rfl hAssoc.symm
        (yonedaComp_src_eq T β₁ α₁) (yonedaComp_src_eq T β₂ α₂) (yonedaComp_tgt_eq T β₂ α₂)
        (G.whiskerR₃ (yonedaCompNatRaw T β₂ α₂) id_a)
        (G.whiskerR₃ (D.hcomp (D.id₂ (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))) id_a)).trans
      (s2_conj_transport_eq D rfl hAssoc.symm
        (yonedaComp_src_eq T β₁ α₁) (yonedaComp_tgt_eq T β₂ α₂)
        (G.whiskerR₃_vcomp (yonedaCompNatRaw T β₂ α₂)
          (D.hcomp (D.id₂ (binCompRaw T g₂ f₂)) (y₃ T (T.comp₃ Ψ Φ))) id_a).symm))

private theorem yonedaCompNat_nat_rhs (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).hcomp
          ((st T).whiskerR₃ (y₃_path T Ψ) (.cons f₂ .nil))
          ((st T).whiskerL₃ (.cons g₁ .nil) (y₃_path T Φ)))
        (((st T).hom a c).id₂ (stBinCompTo T g₁ f₁)))
      (yonedaCompNatHom T β₁ α₁) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T β₂ α₂).symm)
      (D.vcomp
        (s2TransportHom2 D rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm
          (G.whiskerR₃
            (D.vcomp
              (D.hcomp
                (D.hcomp (G.whiskerR₃ (y₃ T Ψ) (y₁ T f₂))
                  (G.whiskerL₃ (y₁ T g₁) (y₃ T Φ)))
                (D.id₂ (binCompRaw T g₁ f₁)))
              (yonedaCompNatRaw T β₁ α₁))
            id_a))
        (D.eqToHom₂ (yonedaComp_src_eq T β₁ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  have hAssoc := G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a
  have hAssoc₁₂ := G.assoc₁ (y₁ T g₁) (y₁ T f₂) id_a
  have hAssoc₁₁ := G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a
  have hBin1 : (stBinCompTo T g₁ f₁).1 =
      s2TransportHom D rfl hAssoc₁₁.symm (G.whiskerR₂ (binCompRaw T g₁ f₁) id_a) := rfl
  have hIdL :
      ((st T).hom a c).id₂ (stBinCompTo T g₁ f₁) =
        D.vcomp (D.eqToHom₂ hBin1.symm)
          (D.vcomp (s2TransportHom2 D rfl hAssoc₁₁.symm
              (G.whiskerR₃ (D.id₂ (binCompRaw T g₁ f₁)) id_a))
            (D.eqToHom₂ hBin1)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl hAssoc₁₁.symm hBin1).symm.trans
      (s2_conj_transport_eq D rfl hAssoc₁₁.symm hBin1 hBin1 (G.whiskerR₃_id (binCompRaw T g₁ f₁) id_a).symm))
  have hMid₂ : (((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₂ .nil))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₂))).1 =
      s2TransportHom D hAssoc₁₁.symm hAssoc.symm
        (G.whiskerR₂
          (D.comp₁ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₂)) (G.whiskerL₂ (y₁ T g₁) (y₂ T α₂))) id_a) :=
    (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T β₂ f₂)) (st_whiskerL₂_y₂_eq T g₁ α₂)).trans
      ((s2TransportHom_comp₁ D hAssoc₁₁.symm hAssoc₁₂.symm hAssoc.symm _ _).trans
        (congrArg (s2TransportHom D hAssoc₁₁.symm hAssoc.symm)
          (G.whiskerR₂_comp _ _ id_a).symm))
  have hMid₁ : (((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β₁) (.cons f₂ .nil))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))).1 =
      s2TransportHom D hAssoc₁₁.symm hAssoc.symm
        (G.whiskerR₂
          (D.comp₁ (G.whiskerR₂ (y₂ T β₁) (y₁ T f₂)) (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a) :=
    (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T β₁ f₂)) (st_whiskerL₂_y₂_eq T g₁ α₁)).trans
      ((s2TransportHom_comp₁ D hAssoc₁₁.symm hAssoc₁₂.symm hAssoc.symm _ _).trans
        (congrArg (s2TransportHom D hAssoc₁₁.symm hAssoc.symm)
          (G.whiskerR₂_comp _ _ id_a).symm))
  let mMid := D.hcomp (G.whiskerR₃ (y₃ T Ψ) (y₁ T f₂)) (G.whiskerL₃ (y₁ T g₁) (y₃ T Φ))
  let mBin := D.id₂ (binCompRaw T g₁ f₁)
  have hRHS_h1 :=
    st_hcomp_conj_whiskerR T
      ((st T).whiskerR₃ (y₃_path T Ψ) (.cons f₂ .nil))
      ((st T).whiskerL₃ (.cons g₁ .nil) (y₃_path T Φ))
      id_a hAssoc₁₁.symm hAssoc₁₂.symm hAssoc.symm
      (st_whiskerR₂_y₂_eq T β₁ f₂) (st_whiskerR₂_y₂_eq T β₂ f₂)
      (st_whiskerL₂_y₂_eq T g₁ α₁) (st_whiskerL₂_y₂_eq T g₁ α₂)
      (G.whiskerR₃ (y₃ T Ψ) (y₁ T f₂)) (G.whiskerL₃ (y₁ T g₁) (y₃ T Φ))
      (st_whiskerR₃_y₃ T Ψ f₂) (st_whiskerL₃_y₃ T g₁ Φ)
      hMid₁ hMid₂
  have hRHS_h2 :=
    st_hcomp_conj_whiskerR T
      (((st T).hom a c).hcomp ((st T).whiskerR₃ (y₃_path T Ψ) (.cons f₂ .nil))
        ((st T).whiskerL₃ (.cons g₁ .nil) (y₃_path T Φ)))
      (((st T).hom a c).id₂ (stBinCompTo T g₁ f₁))
      id_a rfl hAssoc₁₁.symm hAssoc.symm
      hMid₁ hMid₂ hBin1 hBin1
      mMid mBin hRHS_h1 hIdL
      (yonedaComp_tgt_eq T β₁ α₁) (yonedaComp_tgt_eq T β₂ α₂)
  exact (st_vcomp_conj T _ (yonedaCompNatHom T β₁ α₁) rfl hAssoc.symm
      (yonedaComp_src_eq T β₁ α₁) (yonedaComp_tgt_eq T β₁ α₁) (yonedaComp_tgt_eq T β₂ α₂)
      (G.whiskerR₃ (D.hcomp mMid mBin) id_a)
      (G.whiskerR₃ (yonedaCompNatRaw T β₁ α₁) id_a)
      hRHS_h2 (yonedaCompNatHom_eq_G T β₁ α₁)).trans
    (s2_conj_transport_eq D rfl hAssoc.symm
      (yonedaComp_src_eq T β₁ α₁) (yonedaComp_tgt_eq T β₂ α₂)
      (G.whiskerR₃_vcomp (D.hcomp mMid mBin) (yonedaCompNatRaw T β₁ α₁) id_a).symm)

theorem yonedaCompNat_naturality (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g₁ g₂} {α₁ α₂ : T.Hom₂ f₁ f₂}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    ((st T).hom a c).vcomp (yonedaCompNatHom T β₂ α₂)
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g₂ f₂))
        (y₃_path T (T.comp₃ Ψ Φ))) =
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).hcomp ((st T).whiskerR₃ (y₃_path T Ψ) (.cons f₂ .nil))
          ((st T).whiskerL₃ (.cons g₁ .nil) (y₃_path T Φ)))
        (((st T).hom a c).id₂ (stBinCompTo T g₁ f₁)))
      (yonedaCompNatHom T β₁ α₁) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  have hAssoc := G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a
  exact (yonedaCompNat_nat_lhs T Ψ Φ).trans ((congrArg (fun m =>
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T β₂ α₂).symm)
      (D.vcomp (s2TransportHom2 D rfl hAssoc.symm (G.whiskerR₃ m id_a))
        (D.eqToHom₂ (yonedaComp_src_eq T β₁ α₁))))
    (yonedaCompNatRaw_naturality T Ψ Φ)).trans (yonedaCompNat_nat_rhs T Ψ Φ).symm)

/-! ### Part 3: `yonedaCompNat_id` -/

abbrev lift01 (C : Bicategory) {x : C.Obj} {u : C.Hom x x} (q : C.Hom2 (C.id₁ x) u) :
    (strictifyBicat C).Hom2 (.nil) (.cons u .nil) :=
  C.vcomp (C.rightUnitorInv u) q

theorem lift01_eq_hcomp (C : Bicategory) {x : C.Obj} {u : C.Hom x x} (q : C.Hom2 (C.id₁ x) u) :
    C.vcomp (C.hcomp q (C.id₂ (C.id₁ x))) (C.leftUnitorInv (C.id₁ x)) = lift01 C q := by
  dsimp only [lift01]
  have h1 := C.rightUnitorInv_natural q
  have h2 : C.leftUnitorInv (C.id₁ x) = C.rightUnitorInv (C.id₁ x) := by
    have h := C.leftUnitor_id_eq_rightUnitor_id x
    have h' := congrArg (fun t => C.vcomp (C.leftUnitorInv (C.id₁ x))
      (C.vcomp t (C.rightUnitorInv (C.id₁ x)))) h
    rw [C.rightUnitor_hom_inv, C.vcomp_id, ← C.vcomp_assoc, C.leftUnitor_inv_hom, C.id_vcomp] at h'
    exact h'.symm
  rw [h2, ← h1]

theorem gpsComp2Split_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (u : T.Hom₁ a b) :
    (T.hom a c).vcomp (gpsComp2Split T (T.id₂ g) (T.id₂ u)) ((T.comp a b c).mapIdHom (g, u)) =
      (T.hom a c).vcomp
        ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (g, u)) ((T.comp a b c).mapIdHom (g, u)))
        ((T.hom a c).leftUnitorInv ((T.hom a c).id₁ (T.comp₁ g u))) := by
  let B := T.hom a c
  have hLU := (T.comp a b c).map_leftUnitor (a := (g, u)) (b := (g, u)) (T.id₂ g, T.id₂ u)
  dsimp only [Bicategory.prod] at hLU
  rw [(T.hom b c).leftUnitor_id_eq_rightUnitor_id g] at hLU
  -- hLU : B.vcomp (T.comp₃ (ru g) (lu u)) (B.vcomp (mapCompHom _ _) (B.hcomp (mapIdHom (g,u)) (id₂ _))) = B.leftUnitorHom _
  have hM : B.vcomp (gpsComp2Merge T (T.id₂ g) (T.id₂ u))
      (B.hcomp ((T.comp a b c).mapIdHom (g, u)) (B.id₂ (T.comp₂ (T.id₂ g) (T.id₂ u)))) =
      B.leftUnitorHom (T.comp₂ (T.id₂ g) (T.id₂ u)) := by
    dsimp only [gpsComp2Merge]
    rw [B.vcomp_assoc]
    exact hLU
  have hS := congrArg (fun t => B.vcomp (gpsComp2Split T (T.id₂ g) (T.id₂ u))
    (B.vcomp t (B.vcomp (B.leftUnitorInv (T.comp₂ (T.id₂ g) (T.id₂ u)))
      ((T.comp a b c).mapIdHom (g, u))))) hM
  simp only [B.vcomp_assoc] at hS
  rw [← B.vcomp_assoc (gpsComp2Split T (T.id₂ g) (T.id₂ u)) (gpsComp2Merge T (T.id₂ g) (T.id₂ u)),
      gpsComp2Split_merge, B.id_vcomp,
      ← B.vcomp_assoc (B.leftUnitorHom _) (B.leftUnitorInv _),
      B.leftUnitor_hom_inv, B.id_vcomp] at hS
  rw [← hS]
  have hNat := B.leftUnitorInv_natural ((T.comp a b c).mapIdHom (g, u))
  rw [← hNat, ← B.vcomp_assoc, B.interchange, B.vcomp_id, B.id_vcomp]

theorem yonedaCompNatBicat_id (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let u := T.comp₁ f x
    let a_gfx := T.assoc₂ g f x
    let pId := B.vcomp
      (T.comp₃ ((T.comp a b c).mapIdHom (g, f)) ((T.hom z a).id₂ (T.id₂ x)))
      ((T.comp z a c).mapIdHom (T.comp₁ g f, x))
    let qId₁ := (T.comp z b c).mapIdHom (g, u)
    let qId₂ := B.vcomp
      (T.comp₃ ((T.hom b c).id₂ (T.id₂ g)) ((T.comp z a b).mapIdHom (f, x)))
      ((T.comp z b c).mapIdHom (g, u))
    B.vcomp (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x)
      (B.hcomp (B.id₂ a_gfx) pId) =
    B.vcomp (B.hcomp qId₁ (B.hcomp qId₂ (B.id₂ a_gfx)))
      (B.vcomp (B.leftUnitorInv (B.comp₁ (B.id₁ (T.comp₁ g u)) a_gfx))
        (B.vcomp (B.leftUnitorInv a_gfx) (B.rightUnitorHom a_gfx))) := by
  let B := T.hom z c
  let u := T.comp₁ f x
  let a_gfx := T.assoc₂ g f x
  let pId := B.vcomp
    (T.comp₃ ((T.comp a b c).mapIdHom (g, f)) ((T.hom z a).id₂ (T.id₂ x)))
    ((T.comp z a c).mapIdHom (T.comp₁ g f, x))
  let qId₁ := (T.comp z b c).mapIdHom (g, u)
  let qId₂ := B.vcomp
    (T.comp₃ ((T.hom b c).id₂ (T.id₂ g)) ((T.comp z a b).mapIdHom (f, x)))
    ((T.comp z b c).mapIdHom (g, u))
  have hNat := (T.assoc z a b c).toFun.nat_id ((g, f), x)
  -- Post-compose both sides with assocHom ∘ (gpsComp2Split ⋆ id)
  have h1 := congrArg (fun t =>
    B.vcomp (B.assocHom (T.comp₂ (T.id₂ g) (T.id₂ u))
        (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) a_gfx)
      (B.vcomp (B.hcomp (gpsComp2Split T (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) (B.id₂ a_gfx)) t))
    hNat
  -- RHS is our LHS
  have hRHS :
      B.vcomp (B.assocHom (T.comp₂ (T.id₂ g) (T.id₂ u))
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) a_gfx)
        (B.vcomp (B.hcomp (gpsComp2Split T (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) (B.id₂ a_gfx))
          (B.vcomp ((T.assoc z a b c).toFun.natHom (a := ((g, f), x)) (b := ((g, f), x))
              ((T.id₂ g, T.id₂ f), T.id₂ x))
            (B.hcomp (B.id₂ a_gfx) pId))) =
      B.vcomp (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x)
        (B.hcomp (B.id₂ a_gfx) pId) := by
    dsimp only [yonedaCompNatBicat, pId]
    rw [B.vcomp_assoc, B.vcomp_assoc]
  -- Simplify gpsComp2Split ∘ qId₂
  have hSplitQ :
      B.vcomp (gpsComp2Split T (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) qId₂ =
      B.vcomp (B.hcomp qId₁ qId₂) (B.leftUnitorInv (B.id₁ (T.comp₁ g u))) := by
    dsimp only [qId₁, qId₂]
    rw [← B.vcomp_assoc]
    have hSN := gpsComp2Split_natural T ((T.hom b c).id₂ (T.id₂ g)) ((T.comp z a b).mapIdHom (f, x))
    rw [hSN]
    have hIdMap : T.comp₃ ((T.hom b c).id₂ (T.id₂ g)) ((T.hom z b).id₂ (T.id₂ u)) =
        B.id₂ (T.comp₂ (T.id₂ g) (T.id₂ u)) :=
      (T.comp z b c).map_id₂ (a := (g, u)) (b := (g, u)) (T.id₂ g, T.id₂ u)
    rw [hIdMap, B.vcomp_assoc, gpsComp2Split_id, ← B.vcomp_assoc, B.interchange, B.id_vcomp]
  -- Simplify LHS of h1
  have hLHS :
      B.vcomp (B.assocHom (T.comp₂ (T.id₂ g) (T.id₂ u))
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) a_gfx)
        (B.vcomp (B.hcomp (gpsComp2Split T (T.id₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) (B.id₂ a_gfx))
          (B.vcomp (B.hcomp qId₂ (B.id₂ a_gfx))
            (B.vcomp (B.leftUnitorInv a_gfx) (B.rightUnitorHom a_gfx)))) =
      B.vcomp (B.hcomp qId₁ (B.hcomp qId₂ (B.id₂ a_gfx)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ (B.id₁ (T.comp₁ g u)) a_gfx))
          (B.vcomp (B.leftUnitorInv a_gfx) (B.rightUnitorHom a_gfx))) := by
    rw [← B.vcomp_assoc (B.hcomp (gpsComp2Split _ _ _) _), B.interchange, B.id_vcomp, hSplitQ]
    have hInt : B.hcomp (B.vcomp (B.hcomp qId₁ qId₂) (B.leftUnitorInv (B.id₁ (T.comp₁ g u)))) (B.id₂ a_gfx) =
        B.vcomp (B.hcomp (B.hcomp qId₁ qId₂) (B.id₂ a_gfx))
          (B.hcomp (B.leftUnitorInv (B.id₁ (T.comp₁ g u))) (B.id₂ a_gfx)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hInt]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom _ _ _) (B.hcomp (B.hcomp qId₁ qId₂) (B.id₂ a_gfx))]
    have hAN := B.assoc_natural qId₁ qId₂ (B.id₂ a_gfx)
    rw [← hAN, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom _ _ _),
        ← B.leftUnitorInv_comp (B.id₁ (T.comp₁ g u)) a_gfx]
  -- Match Pseudofunctor.comp/prod/prodAssoc mapIdHom with pId and qId₂
  have hPId :
      ((T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))).mapIdHom ((g, f), x) =
        pId := rfl
  have hQId :
      ((T.comp z b c).comp (((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b)).comp
        (Pseudofunctor.prodAssoc (T.hom b c) (T.hom a b) (T.hom z a)))).mapIdHom ((g, f), x) =
        qId₂ := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc, qId₂]
    rw [((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x)) (T.id₂ f, T.id₂ x)),
        ((T.hom z b).id_vcomp _), ((T.hom b c).id_vcomp _)]
  rw [hPId, hQId] at h1
  exact hRHS.symm.trans (h1.symm.trans hLHS)

theorem s2_lift23_id_of_bicat (C : Bicategory)
    {x y : C.Obj} (a : C.Hom x y) (u₁ u₂ : C.Hom y y) (v : C.Hom x x)
    (q₁ : C.Hom2 (C.id₁ y) u₁) (q₂ : C.Hom2 (C.id₁ y) u₂) (p : C.Hom2 (C.id₁ x) v)
    (m : C.Hom2 (C.comp₁ a v) (C.comp₁ u₁ (C.comp₁ u₂ a)))
    (hBicat :
      C.vcomp m (C.hcomp (C.id₂ a) p) =
      C.vcomp (C.hcomp q₁ (C.hcomp q₂ (C.id₂ a)))
        (C.vcomp (C.leftUnitorInv (C.comp₁ (C.id₁ y) a))
          (C.vcomp (C.leftUnitorInv a) (C.rightUnitorHom a)))) :
    let S := strictifyBicat C
    S.vcomp (S.hcomp (S.hcomp (lift01 C q₁) (lift01 C q₂)) (S.id₂ (.cons a .nil)))
      (S.id₂ (.cons a .nil)) =
    S.vcomp (lift23 C m) (S.hcomp (S.id₂ (.cons a .nil)) (lift01 C p)) := by
  let S := strictifyBicat C
  -- Simplify RHS: lift23 C m ∘ (id ⋆ lift01 C p) = r3Inv ∘ m ∘ (id_a ⋆ p)
  have hR_inner :
      C.vcomp (r2Hom C a v) (S.hcomp (S.id₂ (.cons a .nil)) (lift01 C p)) =
        C.hcomp (C.id₂ a) p := by
    change C.vcomp (C.hcomp (C.id₂ a) (C.rightUnitorHom v))
      (C.vcomp
        (C.vcomp (C.hcomp (C.id₂ a) (C.leftUnitorHom (C.comp₁ v (C.id₁ x))))
          (C.assocHom a (C.id₁ x) (C.comp₁ v (C.id₁ x))))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ a (C.id₁ x))) (C.vcomp (C.rightUnitorInv v) p))
          (C.vcomp (C.assocInv a (C.id₁ x) (C.id₁ x))
            (C.hcomp (C.id₂ a) (C.leftUnitorInv (C.id₁ x)))))) = _
    simp only [C.vcomp_assoc]
    have hAN := C.assoc_natural (C.id₂ a) (C.id₂ (C.id₁ x)) (C.vcomp (C.rightUnitorInv v) p)
    rw [C.hcomp_id] at hAN
    rw [← C.vcomp_assoc (C.assocHom a (C.id₁ x) (C.comp₁ v (C.id₁ x))), ← hAN]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocHom a (C.id₁ x) (C.id₁ x)) (C.assocInv a (C.id₁ x) (C.id₁ x)),
        C.assoc_hom_inv, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ a) (C.leftUnitorHom _)),
        C.interchange, C.id_vcomp,
        ← C.leftUnitor_natural (C.vcomp (C.rightUnitorInv v) p)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ a) (C.rightUnitorHom v)),
        C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.rightUnitorHom v) (C.rightUnitorInv v),
        C.rightUnitor_hom_inv, C.id_vcomp]
    rw [C.interchange, C.id_vcomp, C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id]
  have hRHS :
      S.vcomp (lift23 C m) (S.hcomp (S.id₂ (.cons a .nil)) (lift01 C p)) =
      C.vcomp (r3Inv C u₁ u₂ a) (C.vcomp m (C.hcomp (C.id₂ a) p)) := by
    change C.vcomp (C.vcomp (r3Inv C u₁ u₂ a) (C.vcomp m (r2Hom C a v))) _ = _
    simp only [C.vcomp_assoc]
    rw [hR_inner]
  -- Simplify LHS inner: S.hcomp (lift01 C q₁) (lift01 C q₂)
  have hL_inner :
      S.hcomp (lift01 C q₁) (lift01 C q₂) =
        C.vcomp (C.hcomp q₁ (C.vcomp (C.rightUnitorInv u₂) q₂))
          (C.leftUnitorInv (C.id₁ y)) := by
    change C.vcomp
        (C.vcomp (C.hcomp (C.id₂ u₁) (C.leftUnitorHom (C.comp₁ u₂ (C.id₁ y))))
          (C.assocHom u₁ (C.id₁ y) (C.comp₁ u₂ (C.id₁ y))))
        (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv u₁) q₁) (C.vcomp (C.rightUnitorInv u₂) q₂))
          (C.leftUnitorInv (C.id₁ y))) = _
    rw [C.triangle u₁ (C.comp₁ u₂ (C.id₁ y)), ← C.vcomp_assoc, C.interchange,
        ← C.vcomp_assoc (C.rightUnitorHom u₁) (C.rightUnitorInv u₁),
        C.rightUnitor_hom_inv, C.id_vcomp, C.id_vcomp]
  -- Simplify LHS
  have hLHS :
      S.vcomp (S.hcomp (S.hcomp (lift01 C q₁) (lift01 C q₂)) (S.id₂ (.cons a .nil)))
        (S.id₂ (.cons a .nil)) =
      C.vcomp (r3Inv C u₁ u₂ a)
        (C.vcomp (C.hcomp q₁ (C.hcomp q₂ (C.id₂ a)))
          (C.vcomp (C.leftUnitorInv (C.comp₁ (C.id₁ y) a))
            (C.vcomp (C.leftUnitorInv a) (C.rightUnitorHom a)))) := by
    rw [S.vcomp_id]
    change C.vcomp
        (C.vcomp
          (C.hcomp (C.id₂ u₁)
            (C.vcomp (C.hcomp (C.id₂ u₂) (C.leftUnitorHom (C.comp₁ a (C.id₁ x))))
              (C.assocHom u₂ (C.id₁ y) (C.comp₁ a (C.id₁ x)))))
          (C.assocHom u₁ (C.comp₁ u₂ (C.id₁ y)) (C.comp₁ a (C.id₁ x))))
        (C.vcomp (C.hcomp (S.hcomp (lift01 C q₁) (lift01 C q₂)) (C.id₂ (C.comp₁ a (C.id₁ x))))
          (C.leftUnitorInv (C.comp₁ a (C.id₁ x)))) = _
    rw [hL_inner, C.triangle u₂ (C.comp₁ a (C.id₁ x))]
    have hH : C.hcomp (C.vcomp (C.hcomp q₁ (C.vcomp (C.rightUnitorInv u₂) q₂)) (C.leftUnitorInv (C.id₁ y)))
        (C.id₂ (C.comp₁ a (C.id₁ x))) =
      C.vcomp (C.hcomp (C.hcomp q₁ (C.vcomp (C.rightUnitorInv u₂) q₂)) (C.id₂ (C.comp₁ a (C.id₁ x))))
        (C.hcomp (C.leftUnitorInv (C.id₁ y)) (C.id₂ (C.comp₁ a (C.id₁ x)))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hH]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocHom u₁ (C.comp₁ u₂ (C.id₁ y)) (C.comp₁ a (C.id₁ x))),
        ← C.assoc_natural q₁ (C.vcomp (C.rightUnitorInv u₂) q₂) (C.id₂ (C.comp₁ a (C.id₁ x)))]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ u₁) (C.hcomp (C.rightUnitorHom u₂) (C.id₂ (C.comp₁ a (C.id₁ x))))),
        C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.rightUnitorHom u₂) (C.rightUnitorInv u₂),
        C.rightUnitor_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom (C.id₁ y) (C.id₁ y) (C.comp₁ a (C.id₁ x))),
        ← C.leftUnitorInv_comp (C.id₁ y) (C.comp₁ a (C.id₁ x))]
    -- Now pull r3Inv C u₁ u₂ a through the right-hand expression
    dsimp only [r3Inv]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ u₁) (C.hcomp (C.id₂ u₂) (C.rightUnitorInv a))),
        C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
    have hPull1 : C.hcomp q₁ (C.hcomp q₂ (C.rightUnitorInv a)) =
        C.vcomp (C.hcomp q₁ (C.hcomp q₂ (C.id₂ (C.comp₁ a (C.id₁ x)))))
          (C.hcomp (C.id₂ (C.id₁ y)) (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv a))) := by
      rw [C.interchange, C.vcomp_id, C.interchange, C.vcomp_id, C.id_vcomp]
    rw [hPull1, C.vcomp_assoc]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ y)) (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv a))),
        C.leftUnitorInv_natural (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv a)),
        C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ y)) (C.rightUnitorInv a)),
        C.leftUnitorInv_natural (C.rightUnitorInv a),
        C.vcomp_assoc, C.rightUnitor_inv_hom, C.vcomp_id]
  exact hLHS.trans ((congrArg (C.vcomp (r3Inv C u₁ u₂ a)) hBicat.symm).trans hRHS.symm)

/-- Helper: `strictifyMap P` applied to `lift01 B q` is `lift01 C (P.mapHom2 q ∘ P.mapIdHom x)`. -/
theorem strictifyMap_lift01 {B C : Bicategory} (P : Pseudofunctor B C)
    {x : B.Obj} {w : B.Hom x x} (q : B.Hom2 (B.id₁ x) w) :
    (strictifyMap P).mapHom2 (lift01 B q) =
      lift01 C (C.vcomp (P.mapHom2 q) (P.mapIdHom x)) := by
  dsimp only [strictifyMap, lift01, BicatPath1.map]
  rw [P.map_vcomp]
  have hRU : C.vcomp (evalMapInv P (.cons w .nil)) (P.mapHom2 (B.rightUnitorInv w)) =
      C.rightUnitorInv (P.mapHom w) := by
    have h := P.map_rightUnitor w
    have h1 := congrArg (fun t => C.vcomp (evalMapInv P (.cons w .nil))
      (C.vcomp (P.mapHom2 (B.rightUnitorInv w)) (C.vcomp t (C.rightUnitorInv (P.mapHom w))))) h
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (P.mapHom2 (B.rightUnitorInv w)) (P.mapHom2 (B.rightUnitorHom w)),
        ← P.map_vcomp, B.rightUnitor_inv_hom, P.map_id₂, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (P.mapCompHom w (B.id₁ x)) (C.hcomp (C.id₂ (P.mapHom w)) (P.mapIdHom x))] at h1
    change C.vcomp (evalMapInv P (.cons w .nil))
        (C.vcomp (evalMapHom P (.cons w .nil)) (C.rightUnitorInv (P.mapHom w))) =
      C.vcomp (evalMapInv P (.cons w .nil))
        (C.vcomp (P.mapHom2 (B.rightUnitorInv w))
          (C.vcomp (C.rightUnitorHom (P.mapHom w)) (C.rightUnitorInv (P.mapHom w)))) at h1
    rw [← C.vcomp_assoc (evalMapInv P (.cons w .nil)) (evalMapHom P (.cons w .nil)),
        evalMap_inv_hom, C.id_vcomp, C.rightUnitor_hom_inv, C.vcomp_id] at h1
    exact h1.symm
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapInv P (.cons w .nil)) (P.mapHom2 (B.rightUnitorInv w)), hRU]
  rfl

private theorem diag_eqToHom₂_app_eq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {η θ : Diag2Cell F G} (h : η = θ)
    (z : Δ.I) (x : (Δ.K a z).Obj) :
    (((diagramHom2Cat Δ a b).eqToHom₂ h).app z).app x =
      (Δ.K b z).eqToHom₂ (congrArg (fun (κ : Diag2Cell F G) => (κ.app z).app x) h) := by
  subst h; rfl

theorem yonedaCompNatRaw_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let F_raw_id := D.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f))
    let G_raw_id := D.vcomp
      (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f)) (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)))
      (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f)))
    D.vcomp (D.hcomp G_raw_id (D.id₂ (binCompRaw T g f)))
      (D.eqToHom₂ ((D.comp₁_id (binCompRaw T g f)).trans (D.id_comp₁ (binCompRaw T g f)).symm)) =
    D.vcomp (yonedaCompNatRaw T (T.id₂ g) (T.id₂ f))
      (D.hcomp (D.id₂ (binCompRaw T g f)) F_raw_id) := by
  refine Diag3Cell.ext fun (z : T.Obj) => Strict2Mod.ext fun (x : T.Hom₁ z a) => ?_
  let B := T.hom z c
  let S := strictifyBicat B
  let u := T.comp₁ f x
  let a_gfx := T.assoc₂ g f x
  let pId := B.vcomp
    (T.comp₃ ((T.comp a b c).mapIdHom (g, f)) ((T.hom z a).id₂ (T.id₂ x)))
    ((T.comp z a c).mapIdHom (T.comp₁ g f, x))
  let qId₁ := (T.comp z b c).mapIdHom (g, u)
  let qId₂ := B.vcomp
    (T.comp₃ ((T.hom b c).id₂ (T.id₂ g)) ((T.comp z a b).mapIdHom (f, x)))
    ((T.comp z b c).mapIdHom (g, u))
  have hEq1 : ((((diagramGray (gpsDiagData T)).hom a c).eqToHom₂
      ((diagramGray (gpsDiagData T)).compMap_id_eq (y₁ T g) (y₁ T f))).app z).app x =
      S.id₂ .nil :=
    diag_eqToHom₂_app_eq (Δ := gpsDiagData T) _ z x
  have hEq2 : ((((diagramGray (gpsDiagData T)).hom a c).eqToHom₂
      ((((diagramGray (gpsDiagData T)).hom a c).comp₁_id (binCompRaw T g f)).trans
        (((diagramGray (gpsDiagData T)).hom a c).id_comp₁ (binCompRaw T g f)).symm)).app z).app x =
      S.id₂ (.cons a_gfx .nil) :=
    diag_eqToHom₂_app_eq (Δ := gpsDiagData T) _ z x
  have hF_id :
      ((Diag3Cell.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f))).app z).app x =
      lift01 B pId := by
    have hY2 : ((y₂_id_hom T (T.comp₁ g f)).app z).app x =
        lift01 B ((T.comp z a c).mapIdHom (T.comp₁ g f, x)) := by
      have hMod : (gpsCompL₂_id_hom T z a c (T.comp₁ g f)).app x =
          (T.comp z a c).mapIdHom (T.comp₁ g f, x) :=
        Eq.trans
          (congrArg (fun t => B.vcomp t ((T.comp z a c).mapIdHom (T.comp₁ g f, x)))
            ((T.comp z a c).map_id₂ (a := (T.comp₁ g f, x)) (b := (T.comp₁ g f, x))
              (T.id₂ (T.comp₁ g f), T.id₂ x)))
          (B.id_vcomp _)
      change B.vcomp (B.hcomp ((gpsCompL₂_id_hom T z a c (T.comp₁ g f)).app x)
          (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g f) x))))
        (B.leftUnitorInv (B.id₁ (T.comp₁ (T.comp₁ g f) x))) = _
      rw [hMod]
      exact lift01_eq_hcomp B ((T.comp z a c).mapIdHom (T.comp₁ g f, x))
    have hY3 : ((y₃ T ((T.comp a b c).mapIdHom (g, f))).app z).app x =
        B.hcomp (T.comp₃ ((T.comp a b c).mapIdHom (g, f)) ((T.hom z a).id₂ (T.id₂ x)))
          (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g f) x))) := rfl
    change B.vcomp (((y₃ T ((T.comp a b c).mapIdHom (g, f))).app z).app x)
      (((y₂_id_hom T (T.comp₁ g f)).app z).app x) = lift01 B pId
    rw [hY3, hY2]
    dsimp only [lift01, pId]
    have hRU := B.rightUnitorInv_natural
      (T.comp₃ ((T.comp a b c).mapIdHom (g, f)) ((T.hom z a).id₂ (T.id₂ x)))
    exact (B.vcomp_assoc _ _ _).symm.trans ((congrArg (fun t => B.vcomp t _) hRU).trans (B.vcomp_assoc _ _ _))
  have hG_R :
      (((diagramGray (gpsDiagData T)).whiskerR₃ (y₂_id_hom T g) (y₁ T f)).app z).app x =
      lift01 B qId₁ := by
    have hMod : (gpsCompL₂_id_hom T z b c g).app u = qId₁ :=
      Eq.trans
        (congrArg (fun t => B.vcomp t qId₁)
          ((T.comp z b c).map_id₂ (a := (g, u)) (b := (g, u)) (T.id₂ g, T.id₂ u)))
        (B.id_vcomp _)
    change B.vcomp (B.hcomp ((gpsCompL₂_id_hom T z b c g).app u)
        (B.id₂ (B.id₁ (T.comp₁ g u))))
      (B.leftUnitorInv (B.id₁ (T.comp₁ g u))) = _
    rw [hMod]
    exact lift01_eq_hcomp B qId₁
  have hG_L :
      (((diagramGray (gpsDiagData T)).whiskerL₃ (y₁ T g) (y₂_id_hom T f)).app z).app x =
      lift01 B qId₂ := by
    have hInner : ((y₂_id_hom T f).app z).app x = lift01 (T.hom z b) ((T.comp z a b).mapIdHom (f, x)) := by
      have hMod : (gpsCompL₂_id_hom T z a b f).app x = (T.comp z a b).mapIdHom (f, x) :=
        Eq.trans
          (congrArg (fun t => (T.hom z b).vcomp t ((T.comp z a b).mapIdHom (f, x)))
            ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x)) (T.id₂ f, T.id₂ x)))
          ((T.hom z b).id_vcomp _)
      change (T.hom z b).vcomp ((T.hom z b).hcomp ((gpsCompL₂_id_hom T z a b f).app x)
          ((T.hom z b).id₂ ((T.hom z b).id₁ u)))
        ((T.hom z b).leftUnitorInv ((T.hom z b).id₁ u)) = _
      rw [hMod]
      exact lift01_eq_hcomp (T.hom z b) ((T.comp z a b).mapIdHom (f, x))
    change (strictifyMap (gpsCompL T z b c g)).mapHom2 (((y₂_id_hom T f).app z).app x) = _
    rw [hInner]
    have hLift := strictifyMap_lift01 (gpsCompL T z b c g) ((T.comp z a b).mapIdHom (f, x))
    have hFixId : (gpsCompL T z b c g).mapIdHom u = qId₁ :=
      Eq.trans
        (congrArg (fun t => B.vcomp t qId₁)
          ((T.comp z b c).map_id₂ (a := (g, u)) (b := (g, u)) (T.id₂ g, T.id₂ u)))
        (B.id_vcomp _)
    exact hLift.trans (congrArg (fun t => lift01 B (B.vcomp _ t)) hFixId)
  -- Now reduce LHS and RHS to s2_lift23_id_of_bicat
  have hL_step :
      S.vcomp
        (S.hcomp
          (S.vcomp
            (S.hcomp
              ((((diagramGray (gpsDiagData T)).whiskerR₃ (y₂_id_hom T g) (y₁ T f)).app z).app x)
              ((((diagramGray (gpsDiagData T)).whiskerL₃ (y₁ T g) (y₂_id_hom T f)).app z).app x))
            (((((diagramGray (gpsDiagData T)).hom a c).eqToHom₂
              ((diagramGray (gpsDiagData T)).compMap_id_eq (y₁ T g) (y₁ T f))).app z).app x))
          (S.id₂ (.cons a_gfx .nil)))
        (((((diagramGray (gpsDiagData T)).hom a c).eqToHom₂
          ((((diagramGray (gpsDiagData T)).hom a c).comp₁_id (binCompRaw T g f)).trans
            (((diagramGray (gpsDiagData T)).hom a c).id_comp₁ (binCompRaw T g f)).symm)).app z).app x) =
      S.vcomp (S.hcomp (S.hcomp (lift01 B qId₁) (lift01 B qId₂)) (S.id₂ (.cons a_gfx .nil)))
        (S.id₂ (.cons a_gfx .nil)) := by
    rw [hG_R, hG_L, hEq1, hEq2]
    exact congrArg (fun t => S.vcomp (S.hcomp t (S.id₂ (.cons a_gfx .nil))) (S.id₂ (.cons a_gfx .nil)))
      (S.vcomp_id (S.hcomp (lift01 B qId₁) (lift01 B qId₂)))
  have hR_step :
      S.vcomp (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x))
        (S.hcomp (S.id₂ (.cons a_gfx .nil))
          (((Diag3Cell.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f))).app z).app x)) =
      S.vcomp (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x))
        (S.hcomp (S.id₂ (.cons a_gfx .nil)) (lift01 B pId)) :=
    congrArg (fun t => S.vcomp (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x))
      (S.hcomp (S.id₂ (.cons a_gfx .nil)) t)) hF_id
  exact hL_step.trans ((s2_lift23_id_of_bicat B a_gfx _ _ _ qId₁ qId₂ pId
    (yonedaCompNatBicat T z (T.id₂ g) (T.id₂ f) x) (yonedaCompNatBicat_id T z g f x)).trans hR_step.symm)

private theorem s2_conj_transport_eqToHom₂ (C : Strict2Cat) {a b a' b' : C.Obj}
    (ha : a = a') (hb : b = b')
    {f g : C.Hom a b} {f₀ g₀ : C.Hom a' b'}
    (hf : f = s2TransportHom C ha hb f₀) (hg : g = s2TransportHom C ha hb g₀)
    (h : f = g) (h₀ : f₀ = g₀) :
    C.eqToHom₂ h =
      C.vcomp (C.eqToHom₂ hg.symm)
        (C.vcomp (s2TransportHom2 C ha hb (C.eqToHom₂ h₀)) (C.eqToHom₂ hf)) := by
  cases ha; cases hb; cases h₀
  dsimp only [s2TransportHom, s2TransportHom2] at hf hg ⊢
  subst hf; subst hg
  change C.id₂ g = C.vcomp (C.id₂ g) (C.vcomp (C.id₂ g) (C.id₂ g))
  simp only [C.id_vcomp]

private theorem gray_whiskerR₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    {q₁ q₂ : G.Hom₁ b c} {u v : G.Hom₂ q₁ q₂} (e : u = v) (p : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).eqToHom₂ e) p =
      (G.hom a c).eqToHom₂ (congrArg (fun m => G.whiskerR₂ m p) e) := by
  subst e; exact G.whiskerR₃_id u p

private theorem gray_whiskerL₃_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (q : G.Hom₁ b c) {p₁ p₂ : G.Hom₁ a b} {u v : G.Hom₂ p₁ p₂} (e : u = v) :
    G.whiskerL₃ q ((G.hom a b).eqToHom₂ e) =
      (G.hom a c).eqToHom₂ (congrArg (fun m => G.whiskerL₂ q m) e) := by
  subst e; exact G.whiskerL₃_id q u

private theorem gray_whiskerR₃_vcomp_eqToHom₂_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} (Φ : G.Hom₃ β₁ β₂)
    {u : G.Hom₂ (G.comp₁ g₁ (G.id₁ b)) (G.comp₁ g₂ (G.id₁ b))}
    (hu : u = G.whiskerR₂ β₁ (G.id₁ b)) (f : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).vcomp (G.whiskerR₃ Φ (G.id₁ b)) ((G.hom b c).eqToHom₂ hu))
      (G.comp₁ f (G.id₁ a)) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (gray_whiskerR₂_id_whiskerR₂ G β₂ f).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ (G.comp₁ g₁ (G.id₁ b)) f (G.id₁ a)).symm.trans
              (congrArg (fun x => G.comp₁ x (G.id₁ a))
                ((G.assoc₁ g₁ (G.id₁ b) f).trans (congrArg (G.comp₁ g₁) (G.id_comp₁ f)))))
            ((G.assoc₁ (G.comp₁ g₂ (G.id₁ b)) f (G.id₁ a)).symm.trans
              (congrArg (fun x => G.comp₁ x (G.id₁ a))
                ((G.assoc₁ g₂ (G.id₁ b) f).trans (congrArg (G.comp₁ g₂) (G.id_comp₁ f)))))
            (G.whiskerR₃ (G.whiskerR₃ Φ f) (G.id₁ a)))
          ((G.hom a c).eqToHom₂
            ((congrArg (fun m => G.whiskerR₂ m (G.comp₁ f (G.id₁ a))) hu).trans
              (gray_whiskerR₂_id_whiskerR₂ G β₁ f)))) := by
  rw [G.whiskerR₃_vcomp, gray_whiskerR₃_eqToHom₂, gray_whiskerR₃_id_whiskerR₃ G Φ f]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

private theorem gray_whiskerL₃_vcomp_eqToHom₂_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂} (Φ : G.Hom₃ α₁ α₂)
    {u : G.Hom₂ (G.comp₁ f₁ (G.id₁ a)) (G.comp₁ f₂ (G.id₁ a))}
    (hu : u = G.whiskerR₂ α₁ (G.id₁ a)) :
    G.whiskerL₃ (G.comp₁ g (G.id₁ b))
      ((G.hom a b).vcomp (G.whiskerR₃ Φ (G.id₁ a)) ((G.hom a b).eqToHom₂ hu)) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (gray_whiskerL₂_id_whiskerR₂ G g α₂).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
                (G.assoc₁ g f₁ (G.id₁ a)).symm))
            ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
                (G.assoc₁ g f₂ (G.id₁ a)).symm))
            (G.whiskerR₃ (G.whiskerL₃ g Φ) (G.id₁ a)))
          ((G.hom a c).eqToHom₂
            ((congrArg (fun m => G.whiskerL₂ (G.comp₁ g (G.id₁ b)) m) hu).trans
              (gray_whiskerL₂_id_whiskerR₂ G g α₁)))) := by
  rw [G.whiskerL₃_vcomp, gray_whiskerL₃_eqToHom₂, gray_whiskerL₃_id_whiskerR₃ G g Φ]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

private theorem st_whiskerR₂_id₁_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerR (Diag2Cell.id (y₁ T g)) (y₁ T f))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerR₂_val T (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil)).trans ?_
  have h1 := (congrArg (fun m => G.whiskerR₂ m (eval1G T (.cons f .nil)))
      (Diag2Cell.whiskerR_id (y₁ T g) (Diag1Cell.id (gpsDiagData T) b)).symm).trans
    (gray_whiskerR₂_id_whiskerR₂ G (Diag2Cell.id (y₁ T g)) (y₁ T f))
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))) h1).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f .nil)) _)

private theorem st_whiskerL₂_id₁_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).id₁ (.cons f .nil))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T g) (Diag2Cell.id (y₁ T f)))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerL₂_val T (.cons g .nil) (((st T).hom a b).id₁ (.cons f .nil))).trans ?_
  have h1 := (congrArg (fun m => G.whiskerL₂ (eval1G T (.cons g .nil)) m)
      (Diag2Cell.whiskerR_id (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm).trans
    (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g) (Diag2Cell.id (y₁ T f)))
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))) h1).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f .nil)) _)

private theorem stToFun_idHom_conj (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a b
    let id_a : G.Hom₁ a a := G.id₁ a
    (stToFun T a b).mapIdHom f =
      D.vcomp (D.eqToHom₂ rfl)
        (D.vcomp (s2TransportHom2 D rfl rfl (G.whiskerR₃ (y₂_id_hom T f) id_a))
          (D.eqToHom₂ (G.whiskerR₂_id (y₁ T f) id_a).symm)) :=
  (D_id_vcomp_aux ((diagramGray (gpsDiagData T)).hom a b) _).symm
  where
    D_id_vcomp_aux (D : Strict2Cat) {x y : D.Obj} {u v : D.Hom x y} (Φ : D.Hom2 u v) :
        D.vcomp (D.eqToHom₂ rfl) Φ = Φ := D.id_vcomp Φ

private theorem st_whiskerR₃_idHom (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    (st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil) =
      D.vcomp (D.eqToHom₂ (st_whiskerR₂_y₂_eq T (T.id₂ g) f).symm)
        (D.vcomp
          (s2TransportHom2 D hA.symm hA.symm
            (G.whiskerR₃ (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f)) id_a))
          (D.eqToHom₂ (st_whiskerR₂_id₁_eq T g f))) :=
  st_whiskerR₃_of_conj T ((stToFun T b c).mapIdHom g) (.cons f .nil) _ _
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    _ (gray_whiskerR₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₂ T (T.id₂ g)) (y₁ T f))
    (st_whiskerR₂_id₁_eq T g f) (st_whiskerR₂_y₂_eq T (T.id₂ g) f) _
    (gray_whiskerR₃_vcomp_eqToHom₂_id_whiskerR₃ (diagramGray (gpsDiagData T))
      (y₂_id_hom T g) (Diag2Cell.whiskerR_id (y₁ T g) (Diag1Cell.id (gpsDiagData T) b)).symm (y₁ T f))

private theorem st_whiskerL₃_idHom (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    (st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f) =
      D.vcomp (D.eqToHom₂ (st_whiskerL₂_y₂_eq T g (T.id₂ f)).symm)
        (D.vcomp
          (s2TransportHom2 D hA.symm hA.symm
            (G.whiskerR₃ (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)) id_a))
          (D.eqToHom₂ (st_whiskerL₂_id₁_eq T g f))) :=
  st_whiskerL₃_of_conj T (.cons g .nil) ((stToFun T a b).mapIdHom f) _ _
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    _ (gray_whiskerL₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₁ T g) (y₂ T (T.id₂ f)))
    (st_whiskerL₂_id₁_eq T g f) (st_whiskerL₂_y₂_eq T g (T.id₂ f)) _
    (gray_whiskerL₃_vcomp_eqToHom₂_id_whiskerR₃ (diagramGray (gpsDiagData T))
      (y₁ T g) (y₂_id_hom T f) (Diag2Cell.whiskerR_id (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm)

private theorem yonedaComp_src_id_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g f)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ (stBinCompTo T g f)
        (((st T).hom a c).id₁ (.cons (T.comp₁ g f) .nil))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁ (binCompRaw T g f)
            (((diagramGray (gpsDiagData T)).hom a c).id₁ (y₁ T (T.comp₁ g f))))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  exact (congr (congrArg D.comp₁ (rfl : (stBinCompTo T g f).1 =
      s2TransportHom D rfl hA.symm (G.whiskerR₂ (binCompRaw T g f) id_a)))
      (G.whiskerR₂_id (y₁ T (T.comp₁ g f)) id_a).symm).trans
    ((s2TransportHom_comp₁ D rfl rfl hA.symm _ _).trans
      (congrArg (s2TransportHom D rfl hA.symm) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem yonedaCompNat_id_rhs (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    let fMapId : ((st T).hom a c).Hom2 (((st T).hom a c).id₁ (.cons (T.comp₁ g f) .nil))
        (y₂_st T (T.comp₂ (T.id₂ g) (T.id₂ f))) :=
      ((st T).hom a c).vcomp (y₃_path T ((T.comp a b c).mapIdHom (g, f)))
        ((stToFun T a c).mapIdHom (T.comp₁ g f))
    ((st T).hom a c).vcomp (yonedaCompNatHom T (T.id₂ g) (T.id₂ f))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g f)) fMapId) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f)).symm)
      (D.vcomp
        (s2TransportHom2 D rfl hA.symm
          (G.whiskerR₃
            (D.vcomp (yonedaCompNatRaw T (T.id₂ g) (T.id₂ f))
              (D.hcomp (D.id₂ (binCompRaw T g f))
                (D.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f)))))
            id_a))
        (D.eqToHom₂ (yonedaComp_src_id_eq T g f))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have hBin : (stBinCompTo T g f).1 =
      s2TransportHom D rfl hA.symm (G.whiskerR₂ (binCompRaw T g f) id_a) := rfl
  have hIdBin :
      ((st T).hom a c).id₂ (stBinCompTo T g f) =
        D.vcomp (D.eqToHom₂ hBin.symm)
          (D.vcomp (s2TransportHom2 D rfl hA.symm (G.whiskerR₃ (D.id₂ (binCompRaw T g f)) id_a))
            (D.eqToHom₂ hBin)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl hA.symm hBin).symm.trans
      (s2_conj_transport_eq D rfl hA.symm hBin hBin (G.whiskerR₃_id (binCompRaw T g f) id_a).symm))
  have hIdGF : (((st T).hom a c).id₁ (.cons (T.comp₁ g f) .nil)).1 =
      s2TransportHom D rfl rfl (G.whiskerR₂ (D.id₁ (y₁ T (T.comp₁ g f))) id_a) :=
    (G.whiskerR₂_id (y₁ T (T.comp₁ g f)) id_a).symm
  have hY3F : y₃_path T ((T.comp a b c).mapIdHom (g, f)) =
      D.vcomp (D.eqToHom₂ rfl)
        (D.vcomp (s2TransportHom2 D rfl rfl (G.whiskerR₃ (y₃ T ((T.comp a b c).mapIdHom (g, f))) id_a))
          (D.eqToHom₂ rfl)) := by
    change G.whiskerR₃ (y₃ T ((T.comp a b c).mapIdHom (g, f))) id_a =
      D.vcomp (D.id₂ _) (D.vcomp (G.whiskerR₃ (y₃ T ((T.comp a b c).mapIdHom (g, f))) id_a) (D.id₂ _))
    rw [D.id_vcomp, D.vcomp_id]
  let fMapId : ((st T).hom a c).Hom2 (((st T).hom a c).id₁ (.cons (T.comp₁ g f) .nil))
      (y₂_st T (T.comp₂ (T.id₂ g) (T.id₂ f))) :=
    ((st T).hom a c).vcomp (y₃_path T ((T.comp a b c).mapIdHom (g, f)))
      ((stToFun T a c).mapIdHom (T.comp₁ g f))
  have hF_mapId :=
    (st_vcomp_conj T (y₃_path T ((T.comp a b c).mapIdHom (g, f)))
      ((stToFun T a c).mapIdHom (T.comp₁ g f)) rfl rfl hIdGF rfl rfl
      (G.whiskerR₃ (y₃ T ((T.comp a b c).mapIdHom (g, f))) id_a)
      (G.whiskerR₃ (y₂_id_hom T (T.comp₁ g f)) id_a)
      hY3F (stToFun_idHom_conj T (T.comp₁ g f))).trans
      (s2_conj_transport_eq D rfl rfl hIdGF rfl
        (G.whiskerR₃_vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f)) id_a).symm)
  have hRHS_h :=
    st_hcomp_conj_whiskerR T
      (((st T).hom a c).id₂ (stBinCompTo T g f)) fMapId
      id_a rfl rfl hA.symm hBin hBin hIdGF rfl
      (D.id₂ (binCompRaw T g f))
      (D.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f)))
      hIdBin hF_mapId (yonedaComp_src_id_eq T g f) (yonedaComp_src_eq T (T.id₂ g) (T.id₂ f))
  exact (st_vcomp_conj T (yonedaCompNatHom T (T.id₂ g) (T.id₂ f))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g f)) fMapId)
      rfl hA.symm (yonedaComp_src_id_eq T g f)
      (yonedaComp_src_eq T (T.id₂ g) (T.id₂ f)) (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f))
      (G.whiskerR₃ (yonedaCompNatRaw T (T.id₂ g) (T.id₂ f)) id_a)
      (G.whiskerR₃ (D.hcomp (D.id₂ (binCompRaw T g f))
        (D.vcomp (y₃ T ((T.comp a b c).mapIdHom (g, f))) (y₂_id_hom T (T.comp₁ g f)))) id_a)
      (yonedaCompNatHom_eq_G T (T.id₂ g) (T.id₂ f)) hRHS_h).trans
      (s2_conj_transport_eq D rfl hA.symm (yonedaComp_src_id_eq T g f)
        (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f))
        (G.whiskerR₃_vcomp (yonedaCompNatRaw T (T.id₂ g) (T.id₂ f)) _ id_a).symm)

private theorem st_id₁_comp_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).id₁ ((st T).comp₁ (.cons g .nil) (.cons f .nil))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.id ((y₁ T g).comp (y₁ T f))) (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have h1 : D.id₁ (eval1G T ((st T).comp₁ (.cons g .nil) (.cons f .nil))) =
      s2TransportHom D hA.symm hA.symm (D.id₁ (G.comp₁ (G.comp₁ (y₁ T g) (y₁ T f)) id_a)) := by
    have hGen : ∀ {u v : G.Hom₁ a c} (e : u = v), D.id₁ u = s2TransportHom D e e (D.id₁ v) := by
      intro u v e; subst e; rfl
    exact hGen hA.symm
  exact h1.trans (congrArg (s2TransportHom D hA.symm hA.symm)
    (G.whiskerR₂_id (G.comp₁ (y₁ T g) (y₁ T f)) id_a).symm)

private theorem st_midY2_id_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁
        ((st T).whiskerR₂ (y₂_st T (T.id₂ g)) (.cons f .nil))
        ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.id₂ f)))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            (Diag2Cell.whiskerR (y₂ T (T.id₂ g)) (y₁ T f))
            (Diag2Cell.whiskerL (y₁ T g) (y₂ T (T.id₂ f))))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  exact (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T (T.id₂ g) f)) (st_whiskerL₂_y₂_eq T g (T.id₂ f))).trans
    ((s2TransportHom_comp₁ D hA.symm hA.symm hA.symm _ _).trans
      (congrArg (s2TransportHom D hA.symm hA.symm) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem st_gMapId_conj (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
        ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f)))
      (((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil))) =
    D.vcomp (D.eqToHom₂ (st_midY2_id_eq T g f).symm)
      (D.vcomp
        (s2TransportHom2 D hA.symm hA.symm
          (G.whiskerR₃
            (D.vcomp
              (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f))
                (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)))
              (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f))))
            id_a))
        (D.eqToHom₂ (st_id₁_comp_eq T g f))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have hMidId : (((st T).hom a c).comp₁
      ((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil))
      ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).id₁ (.cons f .nil)))).1 =
      s2TransportHom D hA.symm hA.symm
        (G.whiskerR₂ (D.comp₁ (G.whiskerR₂ ((G.hom b c).id₁ (y₁ T g)) (y₁ T f))
          (G.whiskerL₂ (y₁ T g) ((G.hom a b).id₁ (y₁ T f)))) id_a) :=
    (congr (congrArg D.comp₁ (st_whiskerR₂_id₁_eq T g f)) (st_whiskerL₂_id₁_eq T g f)).trans
      ((s2TransportHom_comp₁ D hA.symm hA.symm hA.symm _ _).trans
        (congrArg (s2TransportHom D hA.symm hA.symm) (G.whiskerR₂_comp _ _ id_a).symm))
  have hG_h1 :=
    st_hcomp_conj_whiskerR T
      ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
      ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f))
      id_a hA.symm hA.symm hA.symm (st_whiskerR₂_id₁_eq T g f) (st_whiskerR₂_y₂_eq T (T.id₂ g) f)
      (st_whiskerL₂_id₁_eq T g f) (st_whiskerL₂_y₂_eq T g (T.id₂ f))
      (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f)) (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f))
      (st_whiskerR₃_idHom T g f) (st_whiskerL₃_idHom T g f) hMidId (st_midY2_id_eq T g f)
  have hG_eq :
      ((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil)) =
        D.vcomp (D.eqToHom₂ hMidId.symm)
          (D.vcomp (s2TransportHom2 D hA.symm hA.symm
              (G.whiskerR₃ (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f))) id_a))
            (D.eqToHom₂ (st_id₁_comp_eq T g f))) := by
    rw [gray_whiskerR₃_eqToHom₂ G (G.compMap_id_eq (y₁ T g) (y₁ T f)) id_a]
    exact (st_eqToHom₂_eq T ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil))).trans
      (s2_conj_transport_eqToHom₂ D hA.symm hA.symm (st_id₁_comp_eq T g f) hMidId _ _)
  exact (st_vcomp_conj T
      (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
        ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f)))
      (((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil)))
      hA.symm hA.symm (st_id₁_comp_eq T g f) hMidId (st_midY2_id_eq T g f)
      (G.whiskerR₃ (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f))
        (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f))) id_a)
      (G.whiskerR₃ (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f))) id_a)
      hG_h1 hG_eq).trans
      (s2_conj_transport_eq D hA.symm hA.symm (st_id₁_comp_eq T g f) (st_midY2_id_eq T g f)
        (G.whiskerR₃_vcomp _ _ id_a).symm)

private theorem st_srcL_id_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g f)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁
        (((st T).hom a c).id₁ ((st T).comp₁ (.cons g .nil) (.cons f .nil)))
        (stBinCompTo T g f)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            (Diag2Cell.id ((y₁ T g).comp (y₁ T f))) (binCompRaw T g f))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have h1 : @Eq (D.Hom ((y₁ T (T.comp₁ g f)).comp id_a) ((y₁ T g).comp ((y₁ T f).comp id_a)))
      ((((st T).hom a c).comp₁
        (((st T).hom a c).id₁ ((st T).comp₁ (.cons g .nil) (.cons f .nil)))
        (stBinCompTo T g f)).1)
      (stBinCompTo T g f).1 :=
    congrArg Subtype.val (((st T).hom a c).id_comp₁ (stBinCompTo T g f))
  have h2 : @Eq (D.Hom ((y₁ T (T.comp₁ g f)).comp id_a) ((y₁ T g).comp ((y₁ T f).comp id_a)))
      (stBinCompTo T g f).1
      (s2TransportHom D rfl hA.symm (G.whiskerR₂ (binCompRaw T g f) id_a)) := rfl
  have h3 : D.comp₁ (Diag2Cell.id ((y₁ T g).comp (y₁ T f))) (binCompRaw T g f) = binCompRaw T g f :=
    D.id_comp₁ (binCompRaw T g f)
  exact h1.trans (h2.trans (congrArg (fun m => s2TransportHom D rfl hA.symm (G.whiskerR₂ m id_a)) h3.symm))

private theorem st_unit_id_conj (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    ((st T).hom a c).vcomp
      (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm)
      (((st T).hom a c).eqToHom₂ (((st T).hom a c).comp₁_id (stBinCompTo T g f))) =
    D.vcomp (D.eqToHom₂ (st_srcL_id_eq T g f).symm)
      (D.vcomp (s2TransportHom2 D rfl hA.symm
          (G.whiskerR₃ (D.eqToHom₂ ((D.comp₁_id (binCompRaw T g f)).trans
            (D.id_comp₁ (binCompRaw T g f)).symm)) id_a))
        (D.eqToHom₂ (yonedaComp_src_id_eq T g f))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have h1 : ((st T).hom a c).vcomp
      (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm)
      (((st T).hom a c).eqToHom₂ (((st T).hom a c).comp₁_id (stBinCompTo T g f))) =
    ((st T).hom a c).eqToHom₂
      ((((st T).hom a c).comp₁_id (stBinCompTo T g f)).trans
        (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm) :=
    Strict2Cat.vcomp_eqToHom₂_eq ((st T).hom a c) _ _
  have h2 := gray_whiskerR₃_eqToHom₂ G
    ((D.comp₁_id (binCompRaw T g f)).trans (D.id_comp₁ (binCompRaw T g f)).symm) id_a
  exact h1.trans ((st_eqToHom₂_eq T _).trans
    ((s2_conj_transport_eqToHom₂ D rfl hA.symm (yonedaComp_src_id_eq T g f) (st_srcL_id_eq T g f) _ _).trans
      (s2_conj_transport_eq D rfl hA.symm (yonedaComp_src_id_eq T g f) (st_srcL_id_eq T g f) h2.symm)))

private theorem yonedaCompNat_id_lhs (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
    let gMapId := ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
        ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f)))
      (((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil)))
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp gMapId (((st T).hom a c).id₂ (stBinCompTo T g f)))
      (((st T).hom a c).vcomp
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm)
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).comp₁_id (stBinCompTo T g f)))) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f)).symm)
      (D.vcomp
        (s2TransportHom2 D rfl hA.symm
          (G.whiskerR₃
            (D.vcomp
              (D.hcomp
                (D.vcomp
                  (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f))
                    (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)))
                  (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f))))
                (D.id₂ (binCompRaw T g f)))
              (D.eqToHom₂ ((D.comp₁_id (binCompRaw T g f)).trans
                (D.id_comp₁ (binCompRaw T g f)).symm)))
            id_a))
        (D.eqToHom₂ (yonedaComp_src_id_eq T g f))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have hBin : (stBinCompTo T g f).1 =
      s2TransportHom D rfl hA.symm (G.whiskerR₂ (binCompRaw T g f) id_a) := rfl
  have hIdBin :
      ((st T).hom a c).id₂ (stBinCompTo T g f) =
        D.vcomp (D.eqToHom₂ hBin.symm)
          (D.vcomp (s2TransportHom2 D rfl hA.symm (G.whiskerR₃ (D.id₂ (binCompRaw T g f)) id_a))
            (D.eqToHom₂ hBin)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl hA.symm hBin).symm.trans
      (s2_conj_transport_eq D rfl hA.symm hBin hBin (G.whiskerR₃_id (binCompRaw T g f) id_a).symm))
  let gMapId := ((st T).hom a c).vcomp
    (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
      ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f)))
    (((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil)))
  have hLHS_h :=
    st_hcomp_conj_whiskerR T gMapId (((st T).hom a c).id₂ (stBinCompTo T g f))
      id_a rfl hA.symm hA.symm (st_id₁_comp_eq T g f) (st_midY2_id_eq T g f) hBin hBin
      (D.vcomp (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f)) (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)))
        (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f))))
      (D.id₂ (binCompRaw T g f))
      (st_gMapId_conj T g f) hIdBin (st_srcL_id_eq T g f) (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f))
  exact (st_vcomp_conj T
      (((st T).hom a c).hcomp gMapId (((st T).hom a c).id₂ (stBinCompTo T g f)))
      (((st T).hom a c).vcomp
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm)
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).comp₁_id (stBinCompTo T g f))))
      rfl hA.symm (yonedaComp_src_id_eq T g f) (st_srcL_id_eq T g f) (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f))
      (G.whiskerR₃ (D.hcomp (D.vcomp (D.hcomp (G.whiskerR₃ (y₂_id_hom T g) (y₁ T f))
        (G.whiskerL₃ (y₁ T g) (y₂_id_hom T f)))
        (D.eqToHom₂ (G.compMap_id_eq (y₁ T g) (y₁ T f)))) (D.id₂ (binCompRaw T g f))) id_a)
      (G.whiskerR₃ (D.eqToHom₂ ((D.comp₁_id (binCompRaw T g f)).trans
        (D.id_comp₁ (binCompRaw T g f)).symm)) id_a)
      hLHS_h (st_unit_id_conj T g f)).trans
      (s2_conj_transport_eq D rfl hA.symm (yonedaComp_src_id_eq T g f) (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f))
        (G.whiskerR₃_vcomp _ _ id_a).symm)

theorem yonedaCompNat_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let gMapId := ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapIdHom g) (.cons f .nil))
        ((st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapIdHom f)))
      (((st T).hom a c).eqToHom₂ ((st T).compMap_id_eq (.cons g .nil) (.cons f .nil)))
    let fMapId : ((st T).hom a c).Hom2 (((st T).hom a c).id₁ (.cons (T.comp₁ g f) .nil))
        (y₂_st T (T.comp₂ (T.id₂ g) (T.id₂ f))) :=
      ((st T).hom a c).vcomp (y₃_path T ((T.comp a b c).mapIdHom (g, f)))
        ((stToFun T a c).mapIdHom (T.comp₁ g f))
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp gMapId (((st T).hom a c).id₂ (stBinCompTo T g f)))
      (((st T).hom a c).vcomp
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (stBinCompTo T g f)).symm)
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).comp₁_id (stBinCompTo T g f)))) =
    ((st T).hom a c).vcomp (yonedaCompNatHom T (T.id₂ g) (T.id₂ f))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g f)) fMapId) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA := G.assoc₁ (y₁ T g) (y₁ T f) id_a
  have hL := yonedaCompNat_id_lhs T g f
  have hR := yonedaCompNat_id_rhs T g f
  have hM :=
    congrArg (fun m =>
      D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T (T.id₂ g) (T.id₂ f)).symm)
        (D.vcomp (s2TransportHom2 D rfl hA.symm (G.whiskerR₃ m id_a))
          (D.eqToHom₂ (yonedaComp_src_id_eq T g f))))
      (yonedaCompNatRaw_id T g f)
  exact hL.trans (hM.trans hR.symm)

/-! ### Part 4: `yonedaCompNat_comp` -/


theorem strictifyMap_lift21 {A B : Bicategory} (P : Pseudofunctor A B)
    {x y z : A.Obj} {u₂ : A.Hom y z} {u₁ : A.Hom x y} {w : A.Hom x z}
    (m : A.Hom2 (A.comp₁ u₂ u₁) w) :
    (strictifyMap P).mapHom2 (a := x) (b := z) (f := .cons u₂ (.cons u₁ .nil)) (g := .cons w .nil)
      (lift21 A m) =
    lift21 B (B.vcomp (P.mapHom2 m) (P.mapCompHom u₂ u₁)) := by
  dsimp only [strictifyMap, BicatPath1.map, BicatPath1.eval₁, evalMapHom, evalMapInv, lift21]
  rw [P.map_vcomp]
  simp only [B.vcomp_assoc]
  have hN := P.mapComp_natural (g₁ := A.comp₁ u₂ u₁) (g₂ := w) (f₁ := A.id₁ x) (f₂ := A.id₁ x) m (A.id₂ (A.id₁ x))
  have hN' : B.vcomp (P.mapCompInv w (A.id₁ x)) (P.mapHom2 (A.hcomp m (A.id₂ (A.id₁ x)))) =
      B.vcomp (B.hcomp (P.mapHom2 m) (B.id₂ (P.mapHom (A.id₁ x)))) (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)) := by
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv w (A.id₁ x))
      (B.vcomp t (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)))) hN
    simp only [B.vcomp_assoc] at h1
    rw [P.mapComp_hom_inv, B.vcomp_id, ← B.vcomp_assoc (P.mapCompInv w (A.id₁ x)) (P.mapCompHom w (A.id₁ x)),
        P.mapComp_inv_hom, B.id_vcomp, P.map_id₂] at h1
    exact h1
  have hAss : B.vcomp (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x)))
        (B.vcomp (P.mapCompHom u₂ (A.comp₁ u₁ (A.id₁ x)))
          (B.hcomp (B.id₂ (P.mapHom u₂)) (P.mapCompHom u₁ (A.id₁ x))))) =
      B.vcomp (B.hcomp (P.mapCompHom u₂ u₁) (B.id₂ (P.mapHom (A.id₁ x))))
        (B.assocInv (P.mapHom u₂) (P.mapHom u₁) (P.mapHom (A.id₁ x))) := by
    have hA := P.map_assoc u₂ u₁ (A.id₁ x)
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x)))
        (B.vcomp t (B.assocInv (P.mapHom u₂) (P.mapHom u₁) (P.mapHom (A.id₁ x)))))) hA
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x))) (P.mapHom2 (A.assocHom u₂ u₁ (A.id₁ x))), ← P.map_vcomp, A.assoc_inv_hom,
        P.map_id₂, B.id_vcomp, ← B.vcomp_assoc (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)) (P.mapCompHom (A.comp₁ u₂ u₁) (A.id₁ x)), P.mapComp_inv_hom, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1.symm
  rw [← B.vcomp_assoc (P.mapCompInv w (A.id₁ x)), hN']
  simp only [B.vcomp_assoc]
  have hSp : B.hcomp (B.id₂ (P.mapHom u₂))
      (B.vcomp (P.mapCompHom u₁ (A.id₁ x)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x))) =
      B.vcomp (B.hcomp (B.id₂ (P.mapHom u₂)) (P.mapCompHom u₁ (A.id₁ x)))
        (B.hcomp (B.id₂ (P.mapHom u₂)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x))) := by
    rw [B.interchange, B.id_vcomp]
  have hAss' := congrArg (fun t => B.vcomp t (B.hcomp (B.id₂ (P.mapHom u₂)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x)))) hAss
  simp only [B.vcomp_assoc] at hAss'
  rw [hSp, hAss']
  have hNat := B.assocInv_natural (B.id₂ (P.mapHom u₂)) (B.id₂ (P.mapHom u₁)) (P.mapIdHom x)
  rw [B.hcomp_id (P.mapHom u₂) (P.mapHom u₁)] at hNat
  rw [← hNat, ← B.vcomp_assoc (B.hcomp (P.mapCompHom u₂ u₁) _),
      B.interchange, B.vcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (P.mapHom2 m) _), B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom w)) (P.mapIdInv x)),
      B.interchange, B.id_vcomp, P.mapId_inv_hom]

theorem strictifyPsNat_natInv_single' {B C : Bicategory} {G₁ G₂ : Pseudofunctor B C}
    (η : PseudonaturalTrans G₁ G₂) {x y : B.Obj} (α : B.Hom x y) :
    (strictifyPsNat η).natInv (.cons α .nil) = lift2 C (η.natInv α) := by
  let S := strictifyBicat C
  have hHomInv : S.vcomp (lift2 C (η.natHom α)) (lift2 C (η.natInv α)) =
      S.id₂ (.cons (G₂.mapHom α) (.cons (η.app x) .nil)) := by
    change C.vcomp (lift2 C (η.natHom α)) (lift2 C (η.natInv α)) = C.id₂ _
    dsimp only [lift2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocInv _ _ _), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (η.natHom α) _), C.interchange, η.nat_hom_inv,
        C.id_vcomp, C.hcomp_id, C.id_vcomp, C.assoc_hom_inv]
  have h0 : S.vcomp ((strictifyPsNat η).natInv (.cons α .nil))
      (S.vcomp ((strictifyPsNat η).natHom (.cons α .nil)) (lift2 C (η.natInv α))) =
      (strictifyPsNat η).natInv (.cons α .nil) := by
    rw [strictifyPsNat_natHom_single η α]; erw [hHomInv, S.vcomp_id]
  erw [← S.vcomp_assoc, (strictifyPsNat η).nat_inv_hom, S.id_vcomp] at h0
  exact h0.symm

/-- Generic 4-fold middle-swap lemma for any pseudofunctor `P : M → B`. -/
private theorem pseudofunctor_swap4 {M B : Bicategory} (P : Pseudofunctor M B)
    {o₁ o₂ o₃ o₄ o₅ : M.Obj}
    {x₄ : M.Hom o₄ o₅} {x₃ : M.Hom o₃ o₄} {x₂ : M.Hom o₂ o₃} {x₁ : M.Hom o₁ o₂}
    {o₃' : M.Obj} {x₂' : M.Hom o₃' o₄} {x₃' : M.Hom o₂ o₃'}
    (s : M.Hom2 (M.comp₁ x₃ x₂) (M.comp₁ x₂' x₃')) :
    let ι := B.vcomp (P.mapCompInv x₂' x₃') (B.vcomp (P.mapHom2 s) (P.mapCompHom x₃ x₂))
    B.vcomp (P.mapCompHom (M.comp₁ x₄ x₂') (M.comp₁ x₃' x₁))
      (B.vcomp (B.hcomp (P.mapCompHom x₄ x₂') (P.mapCompHom x₃' x₁))
        (B.vcomp (B.assocInv (P.mapHom x₄) (P.mapHom x₂') (B.comp₁ (P.mapHom x₃') (P.mapHom x₁)))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp ι (B.id₂ (P.mapHom x₁))))
              (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))
                (B.vcomp (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (B.comp₁ (P.mapHom x₂) (P.mapHom x₁)))
                  (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁)))))))) =
    B.vcomp
      (P.mapHom2
        (M.vcomp (M.assocInv x₄ x₂' (M.comp₁ x₃' x₁))
          (M.vcomp (M.hcomp (M.id₂ x₄) (M.assocHom x₂' x₃' x₁))
            (M.vcomp (M.hcomp (M.id₂ x₄) (M.hcomp s (M.id₂ x₁)))
              (M.vcomp (M.hcomp (M.id₂ x₄) (M.assocInv x₃ x₂ x₁))
                (M.assocHom x₄ x₃ (M.comp₁ x₂ x₁)))))))
      (P.mapCompHom (M.comp₁ x₄ x₃) (M.comp₁ x₂ x₁)) := by
  intro ι
  have hAssocInv : ∀ {a b c d : M.Obj} (h : M.Hom c d) (g : M.Hom b c) (f : M.Hom a b),
      B.vcomp (P.mapCompHom (M.comp₁ h g) f)
        (B.vcomp (B.hcomp (P.mapCompHom h g) (B.id₂ (P.mapHom f)))
          (B.assocInv (P.mapHom h) (P.mapHom g) (P.mapHom f))) =
      B.vcomp (P.mapHom2 (M.assocInv h g f))
        (B.vcomp (P.mapCompHom h (M.comp₁ g f))
          (B.hcomp (B.id₂ (P.mapHom h)) (P.mapCompHom g f))) := by
    intro a b c d h g f
    have hA := P.map_assoc h g f
    have h1 := congrArg (fun t => B.vcomp (P.mapHom2 (M.assocInv h g f))
      (B.vcomp t (B.assocInv (P.mapHom h) (P.mapHom g) (P.mapHom f)))) hA
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (P.mapHom2 (M.assocInv h g f)) (P.mapHom2 (M.assocHom h g f)),
        ← P.map_vcomp, M.assoc_inv_hom, P.map_id₂, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1
  have hSp1 : B.hcomp (P.mapCompHom x₄ x₂') (P.mapCompHom x₃' x₁) =
      B.vcomp (B.hcomp (P.mapCompHom x₄ x₂') (B.id₂ (P.mapHom (M.comp₁ x₃' x₁))))
        (B.hcomp (B.id₂ (B.comp₁ (P.mapHom x₄) (P.mapHom x₂'))) (P.mapCompHom x₃' x₁)) := by
    rw [B.interchange, B.vcomp_id, B.id_vcomp]
  rw [hSp1, B.vcomp_assoc]
  have hNat1 : B.vcomp (B.hcomp (B.id₂ (B.comp₁ (P.mapHom x₄) (P.mapHom x₂'))) (P.mapCompHom x₃' x₁))
      (B.assocInv (P.mapHom x₄) (P.mapHom x₂') (B.comp₁ (P.mapHom x₃') (P.mapHom x₁))) =
      B.vcomp (B.assocInv (P.mapHom x₄) (P.mapHom x₂') (P.mapHom (M.comp₁ x₃' x₁)))
        (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁))) := by
    have h := B.assocInv_natural (B.id₂ (P.mapHom x₄)) (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁)
    rw [B.hcomp_id] at h
    exact h
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ _) (P.mapCompHom x₃' x₁)), hNat1]
  simp only [B.vcomp_assoc]
  have hA1 := congrArg (fun t => B.vcomp t
    (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁)))
      (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp ι (B.id₂ (P.mapHom x₁))))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))
            (B.vcomp (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (B.comp₁ (P.mapHom x₂) (P.mapHom x₁)))
              (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))))))))
    (hAssocInv x₄ x₂' (M.comp₁ x₃' x₁))
  simp only [B.vcomp_assoc] at hA1
  rw [hA1]
  have hMid :
      B.vcomp (P.mapCompHom x₂' (M.comp₁ x₃' x₁))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁))
          (B.vcomp (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁))
            (B.vcomp (B.hcomp ι (B.id₂ (P.mapHom x₁)))
              (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁))))) =
      B.vcomp (P.mapHom2 (M.assocHom x₂' x₃' x₁))
        (B.vcomp (P.mapHom2 (M.hcomp s (M.id₂ x₁)))
          (B.vcomp (P.mapHom2 (M.assocInv x₃ x₂ x₁))
            (B.vcomp (P.mapCompHom x₃ (M.comp₁ x₂ x₁))
              (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁))))) := by
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom x₂')) _), ← B.vcomp_assoc (P.mapCompHom x₂' _),
        ← P.map_assoc x₂' x₃' x₁]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (P.mapHom2 (M.assocHom x₂' x₃' x₁)))
    dsimp only [ι]
    have hSpI : B.hcomp (B.vcomp (P.mapCompInv x₂' x₃') (B.vcomp (P.mapHom2 s) (P.mapCompHom x₃ x₂))) (B.id₂ (P.mapHom x₁)) =
        B.vcomp (B.hcomp (P.mapCompInv x₂' x₃') (B.id₂ (P.mapHom x₁)))
          (B.vcomp (B.hcomp (P.mapHom2 s) (B.id₂ (P.mapHom x₁)))
            (B.hcomp (P.mapCompHom x₃ x₂) (B.id₂ (P.mapHom x₁)))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
    rw [hSpI]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (P.mapCompHom x₂' x₃') _), B.interchange, B.id_vcomp,
        P.mapComp_hom_inv, B.hcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc (P.mapCompHom (M.comp₁ x₂' x₃') x₁),
        ← P.map_id₂ x₁, ← P.mapComp_natural s (M.id₂ x₁), P.map_id₂ x₁]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (P.mapHom2 (M.hcomp s (M.id₂ x₁))))
    exact hAssocInv x₃ x₂ x₁
  have hPull :
      B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₂' (M.comp₁ x₃' x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁)))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp ι (B.id₂ (P.mapHom x₁))))
              (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))))) =
      B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocHom x₂' x₃' x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.hcomp s (M.id₂ x₁))))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocInv x₃ x₂ x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₃ (M.comp₁ x₂ x₁)))
              (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)))))) := by
    have hL : B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₂' (M.comp₁ x₃' x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁)))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp ι (B.id₂ (P.mapHom x₁))))
              (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))))) =
        B.hcomp (B.id₂ (P.mapHom x₄))
          (B.vcomp (P.mapCompHom x₂' (M.comp₁ x₃' x₁))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁))
              (B.vcomp (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁))
                (B.vcomp (B.hcomp ι (B.id₂ (P.mapHom x₁)))
                  (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))))) := by
      repeat rw [B.interchange, B.id_vcomp]
    have hR : B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocHom x₂' x₃' x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.hcomp s (M.id₂ x₁))))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocInv x₃ x₂ x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₃ (M.comp₁ x₂ x₁)))
              (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)))))) =
        B.hcomp (B.id₂ (P.mapHom x₄))
          (B.vcomp (P.mapHom2 (M.assocHom x₂' x₃' x₁))
            (B.vcomp (P.mapHom2 (M.hcomp s (M.id₂ x₁)))
              (B.vcomp (P.mapHom2 (M.assocInv x₃ x₂ x₁))
                (B.vcomp (P.mapCompHom x₃ (M.comp₁ x₂ x₁))
                  (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)))))) := by
      repeat rw [B.interchange, B.id_vcomp]
    rw [hL, hR, hMid]
  have hAssoc5 :
      B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₂' (M.comp₁ x₃' x₁)))
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₂')) (P.mapCompHom x₃' x₁)))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocHom (P.mapHom x₂') (P.mapHom x₃') (P.mapHom x₁)))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp ι (B.id₂ (P.mapHom x₁))))
              (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.assocInv (P.mapHom x₃) (P.mapHom x₂) (P.mapHom x₁)))
                (B.vcomp (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (B.comp₁ (P.mapHom x₂) (P.mapHom x₁)))
                  (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))))))) =
      B.vcomp
        (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocHom x₂' x₃' x₁)))
          (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.hcomp s (M.id₂ x₁))))
            (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 (M.assocInv x₃ x₂ x₁)))
              (B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₃ (M.comp₁ x₂ x₁)))
                (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)))))))
        (B.vcomp (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (B.comp₁ (P.mapHom x₂) (P.mapHom x₁)))
          (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))) := by
    rw [← hPull]; simp only [B.vcomp_assoc]
  rw [hAssoc5]
  simp only [B.vcomp_assoc]
  have hPush3 : ∀ {u v : M.Hom o₁ o₄} (m : M.Hom2 u v),
      B.vcomp (P.mapCompHom x₄ v) (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapHom2 m)) =
      B.vcomp (P.mapHom2 (M.hcomp (M.id₂ x₄) m)) (P.mapCompHom x₄ u) := by
    intro u v m
    rw [← P.map_id₂ x₄, ← P.mapComp_natural (M.id₂ x₄) m]
  rw [← B.vcomp_assoc (P.mapCompHom x₄ _), hPush3, B.vcomp_assoc,
      ← B.vcomp_assoc (P.mapCompHom x₄ _), hPush3, B.vcomp_assoc,
      ← B.vcomp_assoc (P.mapCompHom x₄ _), hPush3, B.vcomp_assoc]
  have hNat2 :
      B.vcomp (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)))
        (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (B.comp₁ (P.mapHom x₂) (P.mapHom x₁))) =
      B.vcomp (B.assocHom (P.mapHom x₄) (P.mapHom x₃) (P.mapHom (M.comp₁ x₂ x₁)))
        (B.hcomp (B.id₂ (B.comp₁ (P.mapHom x₄) (P.mapHom x₃))) (P.mapCompHom x₂ x₁)) := by
    have h := B.assoc_natural (B.id₂ (P.mapHom x₄)) (B.id₂ (P.mapHom x₃)) (P.mapCompHom x₂ x₁)
    rw [B.hcomp_id] at h
    exact h
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom x₄)) (B.hcomp (B.id₂ (P.mapHom x₃)) _)), hNat2,
      B.vcomp_assoc (B.assocHom (P.mapHom x₄) _ _),
      ← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom x₄)) (P.mapCompHom x₃ _)),
      ← B.vcomp_assoc (P.mapCompHom x₄ _), ← P.map_assoc x₄ x₃ (M.comp₁ x₂ x₁)]
  simp only [B.vcomp_assoc]
  have hCancel :
      B.vcomp (B.hcomp (P.mapCompHom x₄ x₃) (B.id₂ (P.mapHom (M.comp₁ x₂ x₁))))
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (P.mapHom x₄) (P.mapHom x₃))) (P.mapCompHom x₂ x₁))
          (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))) =
      B.id₂ _ := by
    rw [← B.vcomp_assoc (B.hcomp (P.mapCompHom x₄ x₃) _), B.interchange, B.vcomp_id, B.id_vcomp,
        B.interchange, P.mapComp_hom_inv, P.mapComp_hom_inv, B.hcomp_id]
  rw [hCancel, B.vcomp_id]
  simp only [P.map_vcomp, B.vcomp_assoc]

theorem gpsComp2Split_comp (T : GPSTricategory) (z : T.Obj) {b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {u₁ u₂ u₃ : T.Hom₁ z b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (v₂ : T.Hom₂ u₂ u₃) (v₁ : T.Hom₂ u₁ u₂) :
    let B := T.hom z c
    let b₂ := T.comp₂ β₂ (T.id₂ u₃)
    let b₁ := T.comp₂ β₁ (T.id₂ u₂)
    let b₁' := T.comp₂ β₁ (T.id₂ u₃)
    let c₂ := T.comp₂ (T.id₂ g₂) v₂
    let c₂' := T.comp₂ (T.id₂ g₁) v₂
    let c₁ := T.comp₂ (T.id₂ g₁) v₁
    let φ_g := (gpsCompL₂_vcomp_hom T z b c β₂ β₁).app u₃
    let φ_v := (gpsCompL T z b c g₁).mapCompHom v₂ v₁
    let ι := (gpsCompL₂ T z b c β₁).natInv v₂
    B.vcomp (gpsComp2Split T ((T.hom b c).comp₁ β₂ β₁) ((T.hom z b).comp₁ v₂ v₁))
      ((T.comp z b c).mapCompHom (a := (g₁, u₁)) (b := (g₂, u₂)) (c := (g₃, u₃)) (β₂, v₂) (β₁, v₁)) =
    B.vcomp (B.hcomp φ_g φ_v)
      (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁)))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁))
              (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁))
                (B.hcomp (gpsComp2Split T β₂ v₂) (gpsComp2Split T β₁ v₁))))))) := by
  intro B b₂ b₁ b₁' c₂ c₂' c₁ φ_g φ_v ι
  let A := T.hom b c
  let D := T.hom z b
  let P := T.comp z b c
  let x₄ : (A.prod D).Hom (g₂, u₃) (g₃, u₃) := (β₂, D.id₁ u₃)
  let x₃ : (A.prod D).Hom (g₂, u₂) (g₂, u₃) := (A.id₁ g₂, v₂)
  let x₂ : (A.prod D).Hom (g₁, u₂) (g₂, u₂) := (β₁, D.id₁ u₂)
  let x₁ : (A.prod D).Hom (g₁, u₁) (g₁, u₂) := (A.id₁ g₁, v₁)
  let x₂' : (A.prod D).Hom (g₁, u₃) (g₂, u₃) := (β₁, D.id₁ u₃)
  let x₃' : (A.prod D).Hom (g₁, u₂) (g₁, u₃) := (A.id₁ g₁, v₂)
  let s_swap : (A.prod D).Hom2 ((A.prod D).comp₁ x₃ x₂) ((A.prod D).comp₁ x₂' x₃') :=
    (A.vcomp (A.rightUnitorInv β₁) (A.leftUnitorHom β₁),
     D.vcomp (D.leftUnitorInv v₂) (D.rightUnitorHom v₂))
  let m_g : (A.prod D).Hom2 ((A.prod D).comp₁ x₄ x₂') (A.comp₁ β₂ β₁, D.id₁ u₃) :=
    (A.id₂ (A.comp₁ β₂ β₁), D.leftUnitorHom (D.id₁ u₃))
  let m_v : (A.prod D).Hom2 ((A.prod D).comp₁ x₃' x₁) (A.id₁ g₁, D.comp₁ v₂ v₁) :=
    (A.leftUnitorHom (A.id₁ g₁), D.id₂ (D.comp₁ v₂ v₁))
  let s₂ : (A.prod D).Hom2 (β₂, v₂) ((A.prod D).comp₁ x₄ x₃) :=
    (A.rightUnitorInv β₂, D.leftUnitorInv v₂)
  let s₁ : (A.prod D).Hom2 (β₁, v₁) ((A.prod D).comp₁ x₂ x₁) :=
    (A.rightUnitorInv β₁, D.leftUnitorInv v₁)
  have hSwap := pseudofunctor_swap4 P (x₄ := x₄) (x₁ := x₁) s_swap
  have hRHS_eq :
      B.vcomp (B.hcomp φ_g φ_v)
        (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁)))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁))
                (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁))
                  (B.hcomp (gpsComp2Split T β₂ v₂) (gpsComp2Split T β₁ v₁))))))) =
      B.vcomp (P.mapCompInv (A.comp₁ β₂ β₁, D.id₁ u₃) (A.id₁ g₁, D.comp₁ v₂ v₁))
        (B.vcomp
          (P.mapHom2
            ((A.prod D).vcomp ((A.prod D).hcomp m_g m_v)
              ((A.prod D).vcomp ((A.prod D).assocInv x₄ x₂' ((A.prod D).comp₁ x₃' x₁))
                ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocHom x₂' x₃' x₁))
                  ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).hcomp s_swap ((A.prod D).id₂ x₁)))
                    ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocInv x₃ x₂ x₁))
                      ((A.prod D).vcomp ((A.prod D).assocHom x₄ x₃ ((A.prod D).comp₁ x₂ x₁))
                        ((A.prod D).hcomp s₂ s₁))))))))
          (P.mapCompHom (a := (g₁, u₁)) (b := (g₂, u₂)) (c := (g₃, u₃)) (β₂, v₂) (β₁, v₁))) := by
    have hΦ : B.hcomp φ_g φ_v =
        B.vcomp (B.hcomp (P.mapHom2 m_g) (P.mapHom2 m_v))
          (B.hcomp (P.mapCompHom x₄ x₂') (P.mapCompHom x₃' x₁)) := by
      dsimp only [φ_g, φ_v, gpsCompL₂_vcomp_hom, psNatWhiskerL_mod, psNatWhiskerL_vcomp_hom,
        fixLeft₂_vcomp_hom, gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft,
        Modification.vcomp, m_g, m_v, x₄, x₂', x₃', x₁]
      exact (B.interchange _ _ _ _).symm
    have hSp : B.hcomp (gpsComp2Split T β₂ v₂) (gpsComp2Split T β₁ v₁) =
        B.vcomp (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))
          (B.hcomp (P.mapHom2 s₂) (P.mapHom2 s₁)) := by
      dsimp only [gpsComp2Split, s₂, s₁, x₄, x₃, x₂, x₁]
      exact (B.interchange _ _ _ _).symm
    erw [hΦ, hSp]
    have hIns : B.hcomp (P.mapHom2 m_g) (P.mapHom2 m_v) =
        B.vcomp (P.mapCompInv (A.comp₁ β₂ β₁, D.id₁ u₃) (A.id₁ g₁, D.comp₁ v₂ v₁))
          (B.vcomp (P.mapHom2 ((A.prod D).hcomp m_g m_v))
            (P.mapCompHom ((A.prod D).comp₁ x₄ x₂') ((A.prod D).comp₁ x₃' x₁))) := by
      rw [← B.vcomp_assoc (P.mapCompInv _ _), ← P.mapCompInv_natural m_g m_v,
          B.vcomp_assoc, P.mapComp_inv_hom, B.vcomp_id]
    rw [hIns]
    have hMv := P.map_vcomp ((A.prod D).hcomp m_g m_v)
      ((A.prod D).vcomp ((A.prod D).assocInv x₄ x₂' ((A.prod D).comp₁ x₃' x₁))
        ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocHom x₂' x₃' x₁))
          ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).hcomp s_swap ((A.prod D).id₂ x₁)))
            ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocInv x₃ x₂ x₁))
              ((A.prod D).vcomp ((A.prod D).assocHom x₄ x₃ ((A.prod D).comp₁ x₂ x₁))
                ((A.prod D).hcomp s₂ s₁))))))
    erw [hMv]
    change B.vcomp (B.vcomp (B.vcomp _ (B.vcomp _ _)) _) _ = B.vcomp _ (B.vcomp (B.vcomp _ _) _)
    repeat erw [B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    refine congrArg (B.vcomp _) ?_
    have hAssocL :
        B.vcomp (P.mapCompHom ((A.prod D).comp₁ x₄ x₂') ((A.prod D).comp₁ x₃' x₁))
          (B.vcomp (B.hcomp (P.mapCompHom x₄ x₂') (P.mapCompHom x₃' x₁))
            (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁)))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁))
                    (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁))
                      (B.vcomp (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁))
                        (B.hcomp (P.mapHom2 s₂) (P.mapHom2 s₁))))))))) =
        B.vcomp
          (B.vcomp (P.mapCompHom ((A.prod D).comp₁ x₄ x₂') ((A.prod D).comp₁ x₃' x₁))
            (B.vcomp (B.hcomp (P.mapCompHom x₄ x₂') (P.mapCompHom x₃' x₁))
              (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁)))
                    (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁))
                      (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁))
                        (B.hcomp (P.mapCompInv x₄ x₃) (P.mapCompInv x₂ x₁)))))))))
          (B.hcomp (P.mapHom2 s₂) (P.mapHom2 s₁)) := by
      simp only [B.vcomp_assoc]
    refine Eq.trans hAssocL ?_
    refine Eq.trans (congrArg (fun x => B.vcomp x (B.hcomp (P.mapHom2 s₂) (P.mapHom2 s₁))) hSwap) ?_
    refine Eq.trans (B.vcomp_assoc _ _ _) ?_
    refine Eq.trans (congrArg (B.vcomp _) (P.mapComp_natural s₂ s₁).symm) ?_
    refine Eq.trans (B.vcomp_assoc _ _ _).symm ?_
    refine congrArg (fun x => B.vcomp x (P.mapCompHom (a := (g₁, u₁)) (b := (g₂, u₂)) (c := (g₃, u₃)) (β₂, v₂) (β₁, v₁))) ?_
    refine Eq.trans (P.map_vcomp _ _).symm ?_
    refine congrArg P.mapHom2 ?_
    exact Prod.ext (by dsimp only [A]; simp only [(T.hom b c).vcomp_assoc]) (by dsimp only [D]; simp only [(T.hom z b).vcomp_assoc])
  rw [hRHS_eq]
  dsimp only [gpsComp2Split]
  rw [B.vcomp_assoc]
  apply congrArg (B.vcomp (P.mapCompInv _ _))
  suffices hEqM : ((T.hom b c).rightUnitorInv ((T.hom b c).comp₁ β₂ β₁), (T.hom z b).leftUnitorInv ((T.hom z b).comp₁ v₂ v₁)) =
      ((A.prod D).vcomp ((A.prod D).hcomp m_g m_v)
        ((A.prod D).vcomp ((A.prod D).assocInv x₄ x₂' ((A.prod D).comp₁ x₃' x₁))
          ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocHom x₂' x₃' x₁))
            ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).hcomp s_swap ((A.prod D).id₂ x₁)))
              ((A.prod D).vcomp ((A.prod D).hcomp ((A.prod D).id₂ x₄) ((A.prod D).assocInv x₃ x₂ x₁))
                ((A.prod D).vcomp ((A.prod D).assocHom x₄ x₃ ((A.prod D).comp₁ x₂ x₁))
                  ((A.prod D).hcomp s₂ s₁))))))) by
    exact congrArg (fun m => B.vcomp (P.mapHom2 m) (P.mapCompHom (a := (g₁, u₁)) (b := (g₂, u₂)) (c := (g₃, u₃)) (β₂, v₂) (β₁, v₁))) hEqM
  apply Prod.ext
  · dsimp only [Bicategory.prod, m_g, m_v, x₄, x₃, x₂, x₁, x₂', x₃', s_swap, s₂, s₁]
    have hL1 : A.vcomp (A.hcomp (A.id₂ (A.comp₁ β₂ β₁)) (A.leftUnitorHom (A.id₁ g₁)))
        (A.assocInv β₂ β₁ (A.comp₁ (A.id₁ g₁) (A.id₁ g₁))) =
        A.vcomp (A.assocInv β₂ β₁ (A.id₁ g₁))
          (A.hcomp (A.id₂ β₂) (A.hcomp (A.id₂ β₁) (A.leftUnitorHom (A.id₁ g₁)))) := by
      have h := A.assocInv_natural (A.id₂ β₂) (A.id₂ β₁) (A.leftUnitorHom (A.id₁ g₁))
      rw [A.hcomp_id] at h; exact h
    rw [← A.vcomp_assoc (A.hcomp (A.id₂ _) _), hL1]
    simp only [A.vcomp_assoc]
    have hTri : A.vcomp (A.hcomp (A.id₂ β₁) (A.leftUnitorHom (A.id₁ g₁)))
        (A.assocHom β₁ (A.id₁ g₁) (A.id₁ g₁)) =
        A.hcomp (A.rightUnitorHom β₁) (A.id₂ (A.id₁ g₁)) :=
      A.triangle β₁ (A.id₁ g₁)
    have hIn' :
        A.vcomp (A.hcomp (A.id₂ β₂) (A.hcomp (A.id₂ β₁) (A.leftUnitorHom (A.id₁ g₁))))
          (A.vcomp (A.hcomp (A.id₂ β₂) (A.assocHom β₁ (A.id₁ g₁) (A.id₁ g₁)))
            (A.vcomp (A.hcomp (A.id₂ β₂) (A.hcomp (A.vcomp (A.rightUnitorInv β₁) (A.leftUnitorHom β₁)) (A.id₂ (A.id₁ g₁))))
              (A.hcomp (A.id₂ β₂) (A.assocInv (A.id₁ g₂) β₁ (A.id₁ g₁))))) =
        A.hcomp (A.id₂ β₂) (A.leftUnitorHom (A.comp₁ β₁ (A.id₁ g₁))) := by
      repeat rw [A.interchange, A.id_vcomp]
      apply congrArg (A.hcomp (A.id₂ β₂))
      rw [← A.vcomp_assoc (A.hcomp (A.id₂ β₁) _), hTri,
          ← A.vcomp_assoc (A.hcomp (A.rightUnitorHom β₁) _), A.interchange, A.id_vcomp,
          ← A.vcomp_assoc (A.rightUnitorHom β₁), A.rightUnitor_hom_inv, A.id_vcomp,
          ← A.leftUnitor_comp β₁ (A.id₁ g₁)]
    have hIn'' := congrArg (fun t => A.vcomp t
      (A.vcomp (A.assocHom β₂ (A.id₁ g₂) (A.comp₁ β₁ (A.id₁ g₁))) (A.hcomp (A.rightUnitorInv β₂) (A.rightUnitorInv β₁)))) hIn'
    simp only [A.vcomp_assoc] at hIn''
    rw [hIn'']
    rw [← A.vcomp_assoc (A.hcomp (A.id₂ β₂) _), A.triangle β₂ (A.comp₁ β₁ (A.id₁ g₁)),
        A.interchange, A.rightUnitor_hom_inv, A.id_vcomp]
    have hRU := A.rightUnitor_comp β₂ β₁
    have h1 := congrArg (fun t => A.vcomp (A.assocInv β₂ β₁ (A.id₁ g₁))
      (A.vcomp (A.hcomp (A.id₂ β₂) (A.rightUnitorInv β₁))
        (A.vcomp t (A.rightUnitorInv (A.comp₁ β₂ β₁))))) hRU
    simp only [A.vcomp_assoc] at h1
    rw [A.rightUnitor_hom_inv, A.vcomp_id,
        ← A.vcomp_assoc (A.hcomp (A.id₂ β₂) (A.rightUnitorInv β₁)), A.interchange, A.id_vcomp,
        A.rightUnitor_inv_hom, A.hcomp_id, A.id_vcomp,
        ← A.vcomp_assoc (A.assocInv β₂ β₁ _), A.assoc_inv_hom, A.id_vcomp] at h1
    exact h1
  · dsimp only [Bicategory.prod, m_g, m_v, x₄, x₃, x₂, x₁, x₂', x₃', s_swap, s₂, s₁]
    have hL1 : D.vcomp (D.hcomp (D.leftUnitorHom (D.id₁ u₃)) (D.id₂ (D.comp₁ v₂ v₁)))
        (D.assocInv (D.id₁ u₃) (D.id₁ u₃) (D.comp₁ v₂ v₁)) =
        D.hcomp (D.id₂ (D.id₁ u₃)) (D.leftUnitorHom (D.comp₁ v₂ v₁)) := by
      have hT := D.triangle (D.id₁ u₃) (D.comp₁ v₂ v₁)
      rw [← D.leftUnitor_id_eq_rightUnitor_id] at hT
      have h1 := congrArg (fun t => D.vcomp t (D.assocInv (D.id₁ u₃) (D.id₁ u₃) (D.comp₁ v₂ v₁))) hT
      rw [D.vcomp_assoc, D.assoc_hom_inv, D.vcomp_id] at h1
      exact h1.symm
    rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorHom (D.id₁ u₃)) _), hL1]
    have hIn :
        D.vcomp (D.hcomp (D.id₂ (D.id₁ u₃)) (D.leftUnitorHom (D.comp₁ v₂ v₁)))
          (D.vcomp (D.hcomp (D.id₂ (D.id₁ u₃)) (D.assocHom (D.id₁ u₃) v₂ v₁))
            (D.vcomp (D.hcomp (D.id₂ (D.id₁ u₃)) (D.hcomp (D.vcomp (D.leftUnitorInv v₂) (D.rightUnitorHom v₂)) (D.id₂ v₁)))
              (D.hcomp (D.id₂ (D.id₁ u₃)) (D.assocInv v₂ (D.id₁ u₂) v₁)))) =
        D.hcomp (D.id₂ (D.id₁ u₃)) (D.hcomp (D.id₂ v₂) (D.leftUnitorHom v₁)) := by
      repeat rw [D.interchange, D.id_vcomp]
      apply congrArg (D.hcomp (D.id₂ (D.id₁ u₃)))
      rw [← D.vcomp_assoc (D.leftUnitorHom _), D.leftUnitor_comp v₂ v₁,
          D.vcomp_assoc (D.hcomp (D.leftUnitorHom v₂) _), D.assoc_inv_hom, D.vcomp_id,
          ← D.vcomp_assoc (D.hcomp (D.leftUnitorHom v₂) _), D.interchange, D.id_vcomp,
          ← D.vcomp_assoc (D.leftUnitorHom v₂), D.leftUnitor_hom_inv, D.id_vcomp]
      have hT := D.triangle v₂ v₁
      have h1 := congrArg (fun t => D.vcomp t (D.assocInv v₂ (D.id₁ u₂) v₁)) hT
      rw [D.vcomp_assoc, D.assoc_hom_inv, D.vcomp_id] at h1
      exact h1.symm
    have hIn' := congrArg (fun t => D.vcomp t
      (D.vcomp (D.assocHom (D.id₁ u₃) v₂ (D.comp₁ (D.id₁ u₂) v₁)) (D.hcomp (D.leftUnitorInv v₂) (D.leftUnitorInv v₁)))) hIn
    simp only [D.vcomp_assoc] at hIn'
    rw [hIn']
    have hNat := D.assoc_natural (D.id₂ (D.id₁ u₃)) (D.id₂ v₂) (D.leftUnitorHom v₁)
    rw [D.hcomp_id] at hNat
    rw [← D.vcomp_assoc (D.hcomp (D.id₂ (D.id₁ u₃)) _), hNat, D.vcomp_assoc,
        D.interchange, D.id_vcomp, D.leftUnitor_hom_inv]
    have hLU := D.leftUnitor_comp v₂ v₁
    have h1 := congrArg (fun t => D.vcomp (D.assocHom (D.id₁ u₃) v₂ v₁)
      (D.vcomp (D.hcomp (D.leftUnitorInv v₂) (D.id₂ v₁)) (D.vcomp t (D.leftUnitorInv (D.comp₁ v₂ v₁))))) hLU
    simp only [D.vcomp_assoc] at h1
    rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv v₂) (D.id₂ v₁)) (D.hcomp (D.leftUnitorHom v₂) (D.id₂ v₁)),
        D.interchange, D.id_vcomp,
        D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
        ← D.vcomp_assoc (D.assocHom (D.id₁ u₃) v₂ v₁) (D.assocInv (D.id₁ u₃) v₂ v₁), D.assoc_hom_inv, D.id_vcomp,
        D.leftUnitor_hom_inv, D.vcomp_id] at h1
    exact h1.symm

/-- Pure bicategory rebracketing helper connecting `gpsComp2Split_comp` + `assoc.nat_comp`
    to the right-associated 12-step composite in `yonedaCompNatBicat_comp`. -/
private theorem bicat_comp_reassoc (B : Bicategory)
    {x₁ x₂ x₃ y₁ y₂ y₂' y₃ y₄ y₅ : B.Obj}
    {a₁ : B.Hom x₁ y₁} {a₂ : B.Hom x₂ y₃} {a₃ : B.Hom x₃ y₅}
    {w₁ : B.Hom x₁ x₂} {w₂ : B.Hom x₂ x₃}
    {b₁ : B.Hom y₂ y₃} {b₂ : B.Hom y₄ y₅} {b₁' : B.Hom y₂' y₄} {b₁₂ : B.Hom y₂' y₅}
    {c₁ : B.Hom y₁ y₂} {c₂ : B.Hom y₃ y₄} {c₂' : B.Hom y₂ y₂'} {c₁₂ : B.Hom y₁ y₂'}
    {g₁_m : B.Hom y₁ y₃} {g₂_m : B.Hom y₃ y₅}
    (sp₁ : B.Hom2 g₁_m (B.comp₁ b₁ c₁)) (sp₂ : B.Hom2 g₂_m (B.comp₁ b₂ c₂))
    (m₁ : B.Hom2 (B.comp₁ a₂ w₁) (B.comp₁ g₁_m a₁))
    (m₂ : B.Hom2 (B.comp₁ a₃ w₂) (B.comp₁ g₂_m a₂))
    (ι : B.Hom2 (B.comp₁ c₂ b₁) (B.comp₁ b₁' c₂'))
    (φ_g : B.Hom2 (B.comp₁ b₂ b₁') b₁₂) (φ_f' : B.Hom2 (B.comp₁ c₂' c₁) c₁₂) :
    let n₁ := B.vcomp (B.assocHom b₁ c₁ a₁) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁)
    let n₂ := B.vcomp (B.assocHom b₂ c₂ a₂) (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂)
    B.vcomp (B.assocHom b₁₂ c₁₂ a₁)
      (B.vcomp
        (B.hcomp
          (B.vcomp (B.hcomp φ_g φ_f')
            (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁)))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁))
                    (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁))
                      (B.hcomp sp₂ sp₁)))))))
          (B.id₂ a₁))
        (B.vcomp (B.assocInv g₂_m g₁_m a₁)
          (B.vcomp (B.hcomp (B.id₂ g₂_m) m₁)
            (B.vcomp (B.assocHom g₂_m a₂ w₁)
              (B.vcomp (B.hcomp m₂ (B.id₂ w₁))
                (B.assocInv a₃ w₂ w₁)))))) =
    B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
      (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
        (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
                    (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
                      (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
                        (B.assocInv a₃ w₂ w₁)))))))))) := by
  intro n₁ n₂
  -- Step 1: Move sp₂, sp₁ past assocInv, m₁, assocHom, m₂ on the LHS
  have hSpH : ∀ {u₁ u₂ u₃ : B.Hom y₁ y₅} (f : B.Hom2 u₂ u₃) (g : B.Hom2 u₁ u₂),
      B.hcomp (B.vcomp f g) (B.id₂ a₁) = B.vcomp (B.hcomp f (B.id₂ a₁)) (B.hcomp g (B.id₂ a₁)) := by
    intro _ _ _ f g; rw [B.interchange, B.id_vcomp]
  repeat rw [hSpH]
  simp only [B.vcomp_assoc]
  -- Move (sp₂ ⋆ sp₁) ⋆ id a₁ past assocInv g₂_m g₁_m a₁, id ⋆ m₁, assocHom, m₂ ⋆ id
  have hPushSp :
      B.vcomp (B.hcomp (B.hcomp sp₂ sp₁) (B.id₂ a₁))
        (B.vcomp (B.assocInv g₂_m g₁_m a₁)
          (B.vcomp (B.hcomp (B.id₂ g₂_m) m₁)
            (B.vcomp (B.assocHom g₂_m a₂ w₁)
              (B.hcomp m₂ (B.id₂ w₁))))) =
      B.vcomp (B.assocInv (B.comp₁ b₂ c₂) (B.comp₁ b₁ c₁) a₁)
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁))
          (B.vcomp (B.assocHom (B.comp₁ b₂ c₂) a₂ w₁)
            (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁)))) := by
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp sp₂ sp₁) _), B.assocInv_natural sp₂ sp₁ (B.id₂ a₁)]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocInv (B.comp₁ b₂ c₂) (B.comp₁ b₁ c₁) a₁))
    have hD : B.hcomp sp₂ (B.hcomp sp₁ (B.id₂ a₁)) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.hcomp sp₁ (B.id₂ a₁)))
          (B.hcomp sp₂ (B.id₂ (B.comp₁ g₁_m a₁))) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    have hSwap : B.vcomp (B.hcomp sp₂ (B.id₂ (B.comp₁ g₁_m a₁))) (B.hcomp (B.id₂ g₂_m) m₁) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) m₁) (B.hcomp sp₂ (B.id₂ (B.comp₁ a₂ w₁))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    have hCombSp : B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.hcomp sp₁ (B.id₂ a₁))) (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) m₁) =
        B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁) := by
      rw [B.interchange, B.id_vcomp]
    rw [hD, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp sp₂ _), hSwap]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.hcomp sp₁ (B.id₂ a₁))), hCombSp]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) _))
    have hN := B.assoc_natural sp₂ (B.id₂ a₂) (B.id₂ w₁)
    rw [B.hcomp_id] at hN
    rw [← B.vcomp_assoc (B.hcomp sp₂ _), hN, B.vcomp_assoc, B.interchange, B.id_vcomp]
  have hPushSp' := congrArg (fun t => B.vcomp t (B.assocInv a₃ w₂ w₁)) hPushSp
  simp only [B.vcomp_assoc] at hPushSp'
  rw [hPushSp']
  have hTop :
      B.vcomp (B.assocHom b₁₂ c₁₂ a₁) (B.hcomp (B.hcomp φ_g φ_f') (B.id₂ a₁)) =
      B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
        (B.assocHom (B.comp₁ b₂ b₁') (B.comp₁ c₂' c₁) a₁) :=
    (B.assoc_natural φ_g φ_f' (B.id₂ a₁)).symm
  rw [← B.vcomp_assoc (B.assocHom b₁₂ c₁₂ a₁), hTop, B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁))))
  have hN2 :
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
        (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
          (B.hcomp n₂ (B.id₂ w₁))) =
      B.vcomp (B.assocHom b₂ c₂ (B.comp₁ a₂ w₁))
        (B.vcomp (B.assocHom (B.comp₁ b₂ c₂) a₂ w₁)
          (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁))) := by
    dsimp only [n₂]
    have hSp2 : B.hcomp (B.vcomp (B.assocHom b₂ c₂ a₂) (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂)) (B.id₂ w₁) =
        B.vcomp (B.hcomp (B.assocHom b₂ c₂ a₂) (B.id₂ w₁))
          (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp2]
    simp only [← B.vcomp_assoc]
    apply congrArg (fun t => B.vcomp t (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁)))
    simp only [B.vcomp_assoc]
    exact B.pentagon b₂ c₂ a₂ w₁
  have hN1 :
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
          (B.assocHom b₂ c₂ (B.comp₁ a₂ w₁))) =
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁)))
          (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ (B.comp₁ b₁ c₁) a₁))
            (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁)))) := by
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁))))
    have hSp1 : B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁) =
        B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁)))
          (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁))) := by
      dsimp only [n₁]; rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hSp1, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁))))
    have hNat := B.assoc_natural (B.id₂ b₂) (B.id₂ c₂) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁)
    rw [B.hcomp_id] at hNat
    exact hNat
  -- Rewrite RHS using hN2 and hN1
  have hRHS_simp :
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
            (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
              (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
                (B.assocInv a₃ w₂ w₁))))) =
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁)))
          (B.vcomp (B.assocHom b₂ c₂ (B.comp₁ (B.comp₁ b₁ c₁) a₁))
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁))
              (B.vcomp (B.assocHom (B.comp₁ b₂ c₂) a₂ w₁)
                (B.vcomp (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁))
                  (B.assocInv a₃ w₂ w₁)))))) := by
    have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
      (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
        (B.vcomp t (B.assocInv a₃ w₂ w₁)))) hN2
    simp only [B.vcomp_assoc] at h1
    rw [h1]
    have h2 := congrArg (fun t => B.vcomp t
      (B.vcomp (B.assocHom (B.comp₁ b₂ c₂) a₂ w₁)
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁))
          (B.assocInv a₃ w₂ w₁)))) hN1
    simp only [B.vcomp_assoc] at h2
    exact h2
  rw [hRHS_simp]
  -- Now both sides end with the EXACT SAME tail:
  -- `B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁)) (B.vcomp (B.assocHom ...) ...)`!
  -- So we only need to equate the pure associator+ι prefixes!
  suffices hPref :
      B.vcomp (B.assocHom (B.comp₁ b₂ b₁') (B.comp₁ c₂' c₁) a₁)
        (B.vcomp (B.hcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁)) (B.id₂ a₁))
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' c₁)) (B.id₂ a₁))
            (B.vcomp (B.hcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ c₁))) (B.id₂ a₁))
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ c₁)) (B.id₂ a₁))
                (B.vcomp (B.hcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁)) (B.id₂ a₁))
                  (B.assocInv (B.comp₁ b₂ c₂) (B.comp₁ b₁ c₁) a₁)))))) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
        (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁)))
                  (B.assocHom b₂ c₂ (B.comp₁ (B.comp₁ b₁ c₁) a₁))))))) by
    have h := congrArg (fun t => B.vcomp t
      (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ c₂)) (B.vcomp (B.hcomp sp₁ (B.id₂ a₁)) m₁))
        (B.vcomp (B.assocHom (B.comp₁ b₂ c₂) a₂ w₁)
          (B.vcomp (B.hcomp (B.vcomp (B.hcomp sp₂ (B.id₂ a₂)) m₂) (B.id₂ w₁))
            (B.assocInv a₃ w₂ w₁))))) hPref
    simp only [B.vcomp_assoc] at h
    exact h
  -- Prove hPref by 3 pentagons + assoc_natural on ι!
  -- Pentagon 1 (bottom): (assocHom b₂ c₂ (b₁ c₁) ⋆ id a₁) ∘ assocInv (b₂ c₂) (b₁ c₁) a₁
  have hP1 :
      B.vcomp (B.hcomp (B.assocHom b₂ c₂ (B.comp₁ b₁ c₁)) (B.id₂ a₁))
        (B.assocInv (B.comp₁ b₂ c₂) (B.comp₁ b₁ c₁) a₁) =
      B.vcomp (B.assocInv b₂ (B.comp₁ c₂ (B.comp₁ b₁ c₁)) a₁)
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ (B.comp₁ b₁ c₁) a₁))
          (B.assocHom b₂ c₂ (B.comp₁ (B.comp₁ b₁ c₁) a₁))) := by
    have h := B.pentagon b₂ c₂ (B.comp₁ b₁ c₁) a₁
    have h1 := congrArg (fun t => B.vcomp (B.assocInv b₂ (B.comp₁ c₂ (B.comp₁ b₁ c₁)) a₁)
      (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ (B.comp₁ b₁ c₁) a₁))
        (B.vcomp t (B.assocInv (B.comp₁ b₂ c₂) (B.comp₁ b₁ c₁) a₁)))) h
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₂) (B.assocInv _ _ _)), B.interchange, B.id_vcomp,
        B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocInv b₂ _ _), B.assoc_inv_hom, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1
  have hP2 :
      B.vcomp (B.assocHom (B.comp₁ b₂ b₁') (B.comp₁ c₂' c₁) a₁)
        (B.hcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁)) (B.id₂ a₁)) =
      B.vcomp (B.assocInv b₂ b₁' (B.comp₁ (B.comp₁ c₂' c₁) a₁))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' (B.comp₁ c₂' c₁) a₁))
          (B.assocHom b₂ (B.comp₁ b₁' (B.comp₁ c₂' c₁)) a₁)) := by
    have h := B.pentagon b₂ b₁' (B.comp₁ c₂' c₁) a₁
    have h1 := congrArg (fun t => B.vcomp (B.assocInv b₂ b₁' (B.comp₁ (B.comp₁ c₂' c₁) a₁))
      (B.vcomp t (B.hcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' c₁)) (B.id₂ a₁)))) h
    simp only [B.vcomp_assoc] at h1
    rw [B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.vcomp_id,
        ← B.vcomp_assoc (B.assocInv b₂ b₁' _) (B.assocHom b₂ b₁' _), B.assoc_inv_hom, B.id_vcomp] at h1
    exact h1.symm
  rw [← B.vcomp_assoc (B.assocHom (B.comp₁ b₂ b₁') _ _), hP2, hP1]
  have hPushB2 : ∀ {u v : B.Hom y₁ y₄} (m : B.Hom2 u v),
      B.vcomp (B.assocHom b₂ v a₁) (B.hcomp (B.hcomp (B.id₂ b₂) m) (B.id₂ a₁)) =
      B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp m (B.id₂ a₁))) (B.assocHom b₂ u a₁) := by
    intro u v m
    exact (B.assoc_natural (B.id₂ b₂) m (B.id₂ a₁)).symm
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom b₂ _ a₁), hPushB2, B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom b₂ _ a₁), hPushB2, B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom b₂ _ a₁), hPushB2, B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom b₂ _ a₁), B.assoc_hom_inv, B.id_vcomp]
  have hTopR :
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
        (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁))) =
      B.vcomp (B.assocInv b₂ b₁' (B.comp₁ (B.comp₁ c₂' c₁) a₁))
        (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ b₁') (B.assocInv c₂' c₁ a₁))) := by
    have h := B.assocInv_natural (B.id₂ b₂) (B.id₂ b₁') (B.assocInv c₂' c₁ a₁)
    rw [B.hcomp_id] at h; exact h
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) _), hTopR, B.vcomp_assoc]
  apply congrArg (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ (B.comp₁ c₂' c₁) a₁)))
  -- Now everything on BOTH sides is inside `B.hcomp (B.id₂ b₂) (...)` followed by `assocHom b₂ c₂ _`!
  suffices hInner :
      B.vcomp (B.assocHom b₁' (B.comp₁ c₂' c₁) a₁)
        (B.vcomp (B.hcomp (B.assocHom b₁' c₂' c₁) (B.id₂ a₁))
          (B.vcomp (B.hcomp (B.hcomp ι (B.id₂ c₁)) (B.id₂ a₁))
            (B.vcomp (B.hcomp (B.assocInv c₂ b₁ c₁) (B.id₂ a₁))
              (B.assocInv c₂ (B.comp₁ b₁ c₁) a₁)))) =
      B.vcomp (B.hcomp (B.id₂ b₁') (B.assocInv c₂' c₁ a₁))
        (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁))
          (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁)))
            (B.vcomp (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁))
              (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁))))) by
    have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ b₂) t)
      (B.assocHom b₂ c₂ (B.comp₁ (B.comp₁ b₁ c₁) a₁))) hInner
    have hSp : ∀ {u v w : B.Hom x₁ y₄} (p : B.Hom2 v w) (q : B.Hom2 u v),
        B.hcomp (B.id₂ b₂) (B.vcomp p q) = B.vcomp (B.hcomp (B.id₂ b₂) p) (B.hcomp (B.id₂ b₂) q) := by
      intro _ _ _ p q; rw [B.interchange, B.id_vcomp]
    simp only [hSp, B.vcomp_assoc] at h1
    exact h1
  -- Prove hInner by 2 pentagons + assoc_natural on ι!
  have hP3 :
      B.vcomp (B.assocHom b₁' (B.comp₁ c₂' c₁) a₁)
        (B.hcomp (B.assocHom b₁' c₂' c₁) (B.id₂ a₁)) =
      B.vcomp (B.hcomp (B.id₂ b₁') (B.assocInv c₂' c₁ a₁))
        (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁))
          (B.assocHom (B.comp₁ b₁' c₂') c₁ a₁)) := by
    have h := B.pentagon b₁' c₂' c₁ a₁
    have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ b₁') (B.assocInv c₂' c₁ a₁)) t) h
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₁') _), B.interchange, B.id_vcomp,
        B.assoc_inv_hom, B.hcomp_id, B.id_vcomp] at h1
    exact h1
  have hP4 :
      B.vcomp (B.assocHom (B.comp₁ c₂ b₁) c₁ a₁)
        (B.vcomp (B.hcomp (B.assocInv c₂ b₁ c₁) (B.id₂ a₁))
          (B.assocInv c₂ (B.comp₁ b₁ c₁) a₁)) =
      B.vcomp (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁))
        (B.hcomp (B.id₂ c₂) (B.assocHom b₁ c₁ a₁)) := by
    have h := B.pentagon c₂ b₁ c₁ a₁
    have h1 := congrArg (fun t => B.vcomp (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁))
      (B.vcomp t (B.vcomp (B.hcomp (B.assocInv c₂ b₁ c₁) (B.id₂ a₁))
        (B.assocInv c₂ (B.comp₁ b₁ c₁) a₁)))) h
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (B.assocInv c₂ b₁ _) (B.assocHom c₂ b₁ _), B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.assocHom c₂ b₁ c₁) _), B.interchange, B.id_vcomp,
        B.assoc_hom_inv, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1.symm
  rw [← B.vcomp_assoc (B.assocHom b₁' _ _), hP3, B.vcomp_assoc, B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp (B.id₂ b₁') (B.assocInv c₂' c₁ a₁)))
  apply congrArg (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
  rw [← B.vcomp_assoc (B.assocHom (B.comp₁ b₁' c₂') c₁ a₁),
      ← B.assoc_natural ι (B.id₂ c₁) (B.id₂ a₁), B.hcomp_id, B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
  exact hP4

set_option maxHeartbeats 400000 in
theorem yonedaCompNatBicat_comp (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let u₃ := T.comp₁ f₃ x
    let a₁ := T.assoc₂ g₁ f₁ x
    let a₂ := T.assoc₂ g₂ f₂ x
    let a₃ := T.assoc₂ g₃ f₃ x
    let h₂ := T.comp₂ β₂ α₂
    let h₁ := T.comp₂ β₁ α₁
    let w₁ := T.comp₂ h₁ (T.id₂ x)
    let w₂ := T.comp₂ h₂ (T.id₂ x)
    let b₂ := T.comp₂ β₂ (T.id₂ u₃)
    let b₁ := T.comp₂ β₁ (T.id₂ (T.comp₁ f₂ x))
    let b₁' := T.comp₂ β₁ (T.id₂ u₃)
    let v₂ := T.comp₂ α₂ (T.id₂ x)
    let v₁ := T.comp₂ α₁ (T.id₂ x)
    let c₂ := T.comp₂ (T.id₂ g₂) v₂
    let c₂' := T.comp₂ (T.id₂ g₁) v₂
    let c₁ := T.comp₂ (T.id₂ g₁) v₁
    let pComp := B.vcomp
      (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)) ((T.hom z a).id₂ (T.id₂ x)))
      ((gpsCompL₂_vcomp_hom T z a c h₂ h₁).app x)
    let φ_g := (gpsCompL₂_vcomp_hom T z b c β₂ β₁).app u₃
    let φ_f' := B.vcomp
      ((gpsCompL T z b c g₁).mapHom2 ((gpsCompL₂_vcomp_hom T z a b α₂ α₁).app x))
      ((gpsCompL T z b c g₁).mapCompHom v₂ v₁)
    let ι := (gpsCompL₂ T z b c β₁).natInv v₂
    let n₁ := yonedaCompNatBicat T z β₁ α₁ x
    let n₂ := yonedaCompNatBicat T z β₂ α₂ x
    let n₁₂ := yonedaCompNatBicat T z ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁) x
    B.vcomp n₁₂ (B.hcomp (B.id₂ a₃) pComp) =
    B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
      (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
        (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
                    (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
                      (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
                        (B.assocInv a₃ w₂ w₁)))))))))) := by
  intro B u₃ a₁ a₂ a₃ h₂ h₁ w₁ w₂ b₂ b₁ b₁' v₂ v₁ c₂ c₂' c₁ pComp φ_g φ_f' ι n₁ n₂ n₁₂
  let β₁₂ := (T.hom b c).comp₁ β₂ β₁
  let α₁₂ := (T.hom a b).comp₁ α₂ α₁
  let h₁₂ := T.comp₂ β₁₂ α₁₂
  let φ_α := (gpsCompL₂_vcomp_hom T z a b α₂ α₁).app x
  let m₂ : (((T.hom b c).prod (T.hom a b)).prod (T.hom z a)).Hom ((g₂, f₂), x) ((g₃, f₃), x) :=
    ((β₂, α₂), T.id₂ x)
  let m₁ : (((T.hom b c).prod (T.hom a b)).prod (T.hom z a)).Hom ((g₁, f₁), x) ((g₂, f₂), x) :=
    ((β₁, α₁), T.id₂ x)
  let lu_x := (T.hom z a).leftUnitorHom (T.id₂ x)
  -- Step 1: Factor pComp = (id₂ h₁₂ ⊗ lu_x) ∘ F_assoc.mapCompHom m₂ m₁
  have hPComp : pComp =
      B.vcomp (T.comp₃ ((T.hom a c).id₂ h₁₂) lu_x)
        (B.vcomp
          (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁))
            ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))))
          ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₃ f₃, x)) (h₂, T.id₂ x) (h₁, T.id₂ x))) := by
    dsimp only [pComp, gpsCompL₂_vcomp_hom, psNatWhiskerL_mod, psNatWhiskerL_vcomp_hom,
      fixLeft₂_vcomp_hom, Modification.vcomp, gpsCompL₂, psNatWhiskerL, PseudonaturalTrans.vcomp, fixLeft₂]
    erw [← B.vcomp_assoc, ← B.vcomp_assoc]
    apply congrArg (fun t => B.vcomp t ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₃ f₃, x)) (h₂, T.id₂ x) (h₁, T.id₂ x)))
    have hL := ((T.comp z a c).map_vcomp
      (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₃ f₃, x))
      (f := ((T.hom a c).comp₁ h₂ h₁, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (g := ((T.hom a c).comp₁ h₂ h₁, T.id₂ x))
      (h := (h₁₂, T.id₂ x))
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁), (T.hom z a).id₂ (T.id₂ x))
      ((T.hom a c).id₂ ((T.hom a c).comp₁ h₂ h₁), lu_x)).symm
    have hR := ((T.comp z a c).map_vcomp
      (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₃ f₃, x))
      (f := ((T.hom a c).comp₁ h₂ h₁, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (g := (h₁₂, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (h := (h₁₂, T.id₂ x))
      ((T.hom a c).id₂ h₁₂, lu_x)
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁),
        (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))).symm
    dsimp only [Bicategory.prod] at hL hR
    erw [hL, hR, (T.hom a c).vcomp_id, (T.hom a c).id_vcomp, (T.hom z a).id_vcomp, (T.hom z a).vcomp_id]
  -- Step 2: Use (T.assoc z a b c).toFun.nat_naturality on ((id β₁₂, id α₁₂), lu_x) and nat_comp m₂ m₁
  have hMapId_abc : (T.comp a b c).mapHom2 ((T.hom b c).id₂ β₁₂, (T.hom a b).id₂ α₁₂) =
      (T.hom a c).id₂ h₁₂ :=
    (T.comp a b c).map_id₂ (a := (g₁, f₁)) (b := (g₃, f₃)) (β₁₂, α₁₂)
  have hAssocNat := ((T.assoc z a b c).toFun.nat_naturality
    (a := ((g₁, f₁), x)) (b := ((g₃, f₃), x))
    (f₁ := ((β₁₂, α₁₂), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
    (f₂ := ((β₁₂, α₁₂), T.id₂ x))
    (((T.hom b c).id₂ β₁₂, (T.hom a b).id₂ α₁₂), lu_x)).symm
  change B.vcomp ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₃, f₃), x)) ((β₁₂, α₁₂), T.id₂ x))
      (B.hcomp (B.id₂ a₃) (T.comp₃ ((T.comp a b c).mapHom2 ((T.hom b c).id₂ β₁₂, (T.hom a b).id₂ α₁₂)) lu_x)) =
    B.vcomp
      (B.hcomp (T.comp₃ ((T.hom b c).id₂ β₁₂) (T.comp₃ ((T.hom a b).id₂ α₁₂) lu_x)) (B.id₂ a₁))
      ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₃, f₃), x)) ((β₁₂, α₁₂), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) at hAssocNat
  rw [hMapId_abc] at hAssocNat
  have hG_comp :
      (((T.comp z b c).comp
          (((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b)).comp
            (Pseudofunctor.prodAssoc (T.hom b c) (T.hom a b) (T.hom z a)))).mapCompHom m₂ m₁) =
      B.vcomp
        (T.comp₃ ((T.hom b c).id₂ β₁₂) ((T.comp z a b).mapCompHom (a := (f₁, x)) (b := (f₂, x)) (c := (f₃, x)) (α₂, T.id₂ x) (α₁, T.id₂ x)))
        ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)) := by
    change B.vcomp
      (T.comp₃ ((T.hom b c).vcomp ((T.hom b c).id₂ β₁₂) ((T.hom b c).id₂ β₁₂))
        ((T.hom z b).vcomp ((T.comp z a b).mapHom2 (a := (f₁, x)) (b := (f₃, x)) (((T.hom a b).prod (T.hom z a)).id₂ (α₁₂, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))))
          ((T.comp z a b).mapCompHom (a := (f₁, x)) (b := (f₂, x)) (c := (f₃, x)) (α₂, T.id₂ x) (α₁, T.id₂ x))))
      ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)) = _
    rw [(T.hom b c).id_vcomp, (T.comp z a b).map_id₂, (T.hom z b).id_vcomp]
  have hAssocComp := (T.assoc z a b c).toFun.nat_comp m₂ m₁
  rw [hG_comp] at hAssocComp
  change B.vcomp ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₃, f₃), x)) ((β₁₂, α₁₂), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (B.hcomp (B.id₂ a₃)
        (B.vcomp
          (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁))
            ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))))
          ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₃ f₃, x)) (h₂, T.id₂ x) (h₁, T.id₂ x)))) =
    B.vcomp
      (B.hcomp
        (B.vcomp
          (T.comp₃ ((T.hom b c).id₂ β₁₂) ((T.comp z a b).mapCompHom (a := (f₁, x)) (b := (f₂, x)) (c := (f₃, x)) (α₂, T.id₂ x) (α₁, T.id₂ x)))
          ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)))
        (B.id₂ a₁))
      (B.vcomp (B.assocInv (T.comp₂ β₂ v₂) (T.comp₂ β₁ v₁) a₁)
        (B.vcomp (B.hcomp (B.id₂ (T.comp₂ β₂ v₂)) ((T.assoc z a b c).toFun.natHom m₁))
          (B.vcomp (B.assocHom (T.comp₂ β₂ v₂) a₂ w₁)
            (B.vcomp (B.hcomp ((T.assoc z a b c).toFun.natHom m₂) (B.id₂ w₁))
              (B.assocInv a₃ w₂ w₁))))) at hAssocComp
  -- Combine hPComp, hAssocNat, hAssocComp
  have hStep2 :
      B.vcomp ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₃, f₃), x)) ((β₁₂, α₁₂), T.id₂ x)) (B.hcomp (B.id₂ a₃) pComp) =
      B.vcomp
        (B.hcomp
          (B.vcomp (T.comp₃ ((T.hom b c).id₂ β₁₂) φ_α)
            ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)))
          (B.id₂ a₁))
        (B.vcomp (B.assocInv (T.comp₂ β₂ v₂) (T.comp₂ β₁ v₁) a₁)
          (B.vcomp (B.hcomp (B.id₂ (T.comp₂ β₂ v₂)) ((T.assoc z a b c).toFun.natHom m₁))
            (B.vcomp (B.assocHom (T.comp₂ β₂ v₂) a₂ w₁)
              (B.vcomp (B.hcomp ((T.assoc z a b c).toFun.natHom m₂) (B.id₂ w₁))
                (B.assocInv a₃ w₂ w₁))))) := by
    have hSplit : ∀ {s : B.Obj} {u₁ u₂ u₃ : B.Hom s (T.comp₁ (T.comp₁ g₃ f₃) x)}
        (f : B.Hom2 u₂ u₃) (g : B.Hom2 u₁ u₂),
        B.hcomp (B.id₂ a₃) (B.vcomp f g) = B.vcomp (B.hcomp (B.id₂ a₃) f) (B.hcomp (B.id₂ a₃) g) :=
      fun f g => by rw [B.interchange, B.id_vcomp]
    rw [hPComp]; erw [hSplit]; erw [← B.vcomp_assoc, hAssocNat,
        B.vcomp_assoc, hAssocComp, ← B.vcomp_assoc (B.hcomp (T.comp₃ _ _) _),
        B.interchange, B.id_vcomp]
    have hG :
        B.vcomp
          (T.comp₃ ((T.hom b c).id₂ β₁₂) (T.comp₃ ((T.hom a b).id₂ α₁₂) lu_x))
          (B.vcomp
            (T.comp₃ ((T.hom b c).id₂ β₁₂) ((T.comp z a b).mapCompHom (a := (f₁, x)) (b := (f₂, x)) (c := (f₃, x)) (α₂, T.id₂ x) (α₁, T.id₂ x)))
            ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁))) =
        B.vcomp (T.comp₃ ((T.hom b c).id₂ β₁₂) φ_α)
          ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)) := by
      rw [← B.vcomp_assoc]
      apply congrArg (fun t => B.vcomp t ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₃, T.comp₁ f₃ x)) (β₂, v₂) (β₁, v₁)))
      have hM := ((T.comp z b c).map_vcomp
        (a := (g₁, T.comp₁ f₁ x)) (b := (g₃, T.comp₁ f₃ x))
        (f := (β₁₂, (T.hom z b).comp₁ v₂ v₁))
        (g := (β₁₂, T.comp₂ α₁₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))))
        (h := (β₁₂, T.comp₂ α₁₂ (T.id₂ x)))
        ((T.hom b c).id₂ β₁₂, T.comp₃ ((T.hom a b).id₂ α₁₂) lu_x)
        ((T.hom b c).id₂ β₁₂, (T.comp z a b).mapCompHom (a := (f₁, x)) (b := (f₂, x)) (c := (f₃, x)) (α₂, T.id₂ x) (α₁, T.id₂ x))).symm
      dsimp only [Bicategory.prod] at hM
      rw [hM, (T.hom b c).id_vcomp]
      rfl
    rw [hG]; rfl
  -- Step 3: Post-compose hStep2 with assocHom b₁₂ c₁₂ a₁ ∘ (gpsComp2Split β₁₂ v₁₂ ⋆ id a₁)
  dsimp only [n₁₂, yonedaCompNatBicat]
  rw [B.vcomp_assoc, B.vcomp_assoc, hStep2]
  change B.vcomp (B.assocHom _ _ _)
    (B.vcomp (B.hcomp (gpsComp2Split T β₁₂ (T.comp₂ α₁₂ (T.id₂ x))) (B.id₂ a₁)) (B.vcomp _ _)) = _
  erw [← B.vcomp_assoc (B.hcomp (gpsComp2Split T β₁₂ (T.comp₂ α₁₂ (T.id₂ x))) _),
      B.interchange, B.id_vcomp, ← B.vcomp_assoc (gpsComp2Split T β₁₂ _),
      gpsComp2Split_natural T ((T.hom b c).id₂ β₁₂) φ_α,
      B.vcomp_assoc, gpsComp2Split_comp T z β₂ β₁ v₂ v₁]
  have hComb :
      B.vcomp
        (B.hcomp (T.comp₃ ((T.hom b c).id₂ β₁₂) ((T.hom z b).id₂ (T.id₂ u₃)))
          (T.comp₃ ((T.hom b c).id₂ (T.id₂ g₁)) φ_α))
        (B.hcomp φ_g ((gpsCompL T z b c g₁).mapCompHom v₂ v₁)) =
      B.hcomp φ_g φ_f' := by
    have hId : T.comp₃ ((T.hom b c).id₂ β₁₂) ((T.hom z b).id₂ (T.id₂ u₃)) =
        B.id₂ (T.comp₂ β₁₂ (T.id₂ u₃)) :=
      (T.comp z b c).map_id₂ (a := (g₁, u₃)) (b := (g₃, u₃)) (β₁₂, T.id₂ u₃)
    erw [hId, B.interchange, B.id_vcomp]
    rfl
  erw [← B.vcomp_assoc ((T.hom z c).hcomp (T.comp₃ _ _) _), hComb]
  exact bicat_comp_reassoc B
    (gpsComp2Split T β₁ v₁) (gpsComp2Split T β₂ v₂)
    ((T.assoc z a b c).toFun.natHom m₁) ((T.assoc z a b c).toFun.natHom m₂)
    ι φ_g φ_f'

/-- Right-whiskering a 2-cell in `strictifyBicat B` by a single-edge identity `S.id₂ (.cons w .nil)`:
    clean `B`-level expansion for `lift21`, `lift2`, and `lift23`. -/
private theorem s2_hcomp_lift21_cons1_right (B : Bicategory)
    {x₀ x₁ x₂ x₃ : B.Obj} {g : B.Hom x₂ x₃} {f : B.Hom x₁ x₂} {h : B.Hom x₁ x₃}
    {p₁ p₂ : BicatPath1 B x₀ x₁} (φ : B.Hom2 (B.comp₁ g f) h) (Φ : (strictifyBicat B).Hom2 p₁ p₂) :
    (strictifyBicat B).hcomp (lift21 B φ) Φ =
    B.vcomp (B.hcomp φ Φ) (B.assocInv g f p₁.eval₁) := by
  change B.vcomp
    (B.vcomp (B.hcomp (B.id₂ h) (B.leftUnitorHom p₂.eval₁)) (B.assocHom h (B.id₁ x₁) p₂.eval₁))
    (B.vcomp (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ x₁))) (B.assocInv g f (B.id₁ x₁))) Φ)
      (B.vcomp (B.assocInv g (B.comp₁ f (B.id₁ x₁)) p₁.eval₁)
        (B.hcomp (B.id₂ g)
          (B.vcomp (B.assocInv f (B.id₁ x₁) p₁.eval₁)
            (B.hcomp (B.id₂ f) (B.leftUnitorInv p₁.eval₁)))))) =
    B.vcomp (B.hcomp φ Φ) (B.assocInv g f p₁.eval₁)
  have hSpΦ : B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ x₁))) (B.assocInv g f (B.id₁ x₁))) Φ =
      B.vcomp (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ x₁))) Φ) (B.hcomp (B.assocInv g f (B.id₁ x₁)) (B.id₂ p₁.eval₁)) := by
    rw [B.interchange, B.vcomp_id]
  rw [hSpΦ]
  simp only [B.vcomp_assoc]
  -- Top part: (id h ⋆ lu p₂) ∘ assocHom h (id x₁) p₂ ∘ ((φ ⋆ id) ⋆ Φ) = (φ ⋆ Φ) ∘ (id (g f) ⋆ lu p₁) ∘ assocHom (g f) (id x₁) p₁
  have hTop :
      B.vcomp (B.hcomp (B.id₂ h) (B.leftUnitorHom p₂.eval₁))
        (B.vcomp (B.assocHom h (B.id₁ x₁) p₂.eval₁)
          (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ x₁))) Φ)) =
      B.vcomp (B.hcomp φ Φ)
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g f)) (B.leftUnitorHom p₁.eval₁))
          (B.assocHom (B.comp₁ g f) (B.id₁ x₁) p₁.eval₁)) := by
    rw [← B.assoc_natural φ (B.id₂ (B.id₁ x₁)) Φ,
        ← B.vcomp_assoc (B.hcomp (B.id₂ h) _), B.interchange, B.id_vcomp,
        ← B.leftUnitor_natural Φ, ← B.vcomp_id φ, ← B.interchange, B.vcomp_assoc, B.vcomp_id]
  have hTop' := congrArg (fun t => B.vcomp t
    (B.vcomp (B.hcomp (B.assocInv g f (B.id₁ x₁)) (B.id₂ p₁.eval₁))
      (B.vcomp (B.assocInv g (B.comp₁ f (B.id₁ x₁)) p₁.eval₁)
        (B.hcomp (B.id₂ g) (B.vcomp (B.assocInv f (B.id₁ x₁) p₁.eval₁) (B.hcomp (B.id₂ f) (B.leftUnitorInv p₁.eval₁))))))) hTop
  simp only [B.vcomp_assoc] at hTop'
  rw [hTop']
  apply congrArg (B.vcomp (B.hcomp φ Φ))
  -- Bottom pure coherence in B:
  -- (id (g f) ⋆ lu p₁) ∘ assocHom (g f) (id x₁) p₁ ∘ (assocInv g f (id x₁) ⋆ id p₁) ∘ assocInv g (f id) p₁ ∘ (id g ⋆ (assocInv f id p₁ ∘ (id f ⋆ luInv p₁))) = assocInv g f p₁
  have hP := B.pentagon g f (B.id₁ x₁) p₁.eval₁
  have h1 : B.vcomp (B.assocHom (B.comp₁ g f) (B.id₁ x₁) p₁.eval₁)
      (B.vcomp (B.hcomp (B.assocInv g f (B.id₁ x₁)) (B.id₂ p₁.eval₁))
        (B.vcomp (B.assocInv g (B.comp₁ f (B.id₁ x₁)) p₁.eval₁)
          (B.hcomp (B.id₂ g) (B.assocInv f (B.id₁ x₁) p₁.eval₁)))) =
      B.assocInv g f (B.comp₁ (B.id₁ x₁) p₁.eval₁) := by
    have hA := congrArg (fun t => B.vcomp (B.assocInv g f (B.comp₁ (B.id₁ x₁) p₁.eval₁))
      (B.vcomp t (B.vcomp (B.hcomp (B.assocInv g f (B.id₁ x₁)) (B.id₂ p₁.eval₁))
        (B.vcomp (B.assocInv g (B.comp₁ f (B.id₁ x₁)) p₁.eval₁)
          (B.hcomp (B.id₂ g) (B.assocInv f (B.id₁ x₁) p₁.eval₁)))))) hP
    simp only [B.vcomp_assoc] at hA
    rw [← B.vcomp_assoc (B.assocInv g f _) (B.assocHom g f _), B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.assocHom g f _) _), B.interchange, B.id_vcomp,
        B.assoc_hom_inv, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom g _ _), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.vcomp_id] at hA
    exact hA.symm
  have hSp : B.hcomp (B.id₂ g) (B.vcomp (B.assocInv f (B.id₁ x₁) p₁.eval₁) (B.hcomp (B.id₂ f) (B.leftUnitorInv p₁.eval₁))) =
      B.vcomp (B.hcomp (B.id₂ g) (B.assocInv f (B.id₁ x₁) p₁.eval₁))
        (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ f) (B.leftUnitorInv p₁.eval₁))) := by
    rw [B.interchange, B.id_vcomp]
  have h1' := congrArg (fun t => B.vcomp t (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ f) (B.leftUnitorInv p₁.eval₁)))) h1
  simp only [B.vcomp_assoc] at h1'
  rw [hSp, h1']
  have hNat := B.assocInv_natural (B.id₂ g) (B.id₂ f) (B.leftUnitorHom p₁.eval₁)
  rw [B.hcomp_id] at hNat
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g f)) _), hNat, B.vcomp_assoc,
      B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
      B.leftUnitor_hom_inv, B.hcomp_id, B.hcomp_id, B.vcomp_id]

private theorem s2_hcomp_lift2_left (B : Bicategory)
    {x₀ x₁ x₂ x₂' x₃ : B.Obj}
    {g₁ : B.Hom x₂ x₃} {f₁ : B.Hom x₁ x₂} {g₂ : B.Hom x₂' x₃} {f₂ : B.Hom x₁ x₂'}
    {p₁ p₂ : BicatPath1 B x₀ x₁}
    (ι : B.Hom2 (B.comp₁ g₁ f₁) (B.comp₁ g₂ f₂)) (Φ : (strictifyBicat B).Hom2 p₁ p₂) :
    (strictifyBicat B).hcomp (lift2 B ι) Φ =
    B.vcomp (B.assocHom g₂ f₂ p₂.eval₁)
      (B.vcomp (B.hcomp ι Φ) (B.assocInv g₁ f₁ p₁.eval₁)) := by
  change B.vcomp
    (B.vcomp (B.hcomp (B.id₂ g₂) (B.vcomp (B.hcomp (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁)))
      (B.assocHom g₂ (B.comp₁ f₂ (B.id₁ x₁)) p₂.eval₁))
    (B.vcomp (B.hcomp (lift2 B ι) Φ)
      (B.vcomp (B.assocInv g₁ (B.comp₁ f₁ (B.id₁ x₁)) p₁.eval₁)
        (B.hcomp (B.id₂ g₁)
          (B.vcomp (B.assocInv f₁ (B.id₁ x₁) p₁.eval₁)
            (B.hcomp (B.id₂ f₁) (B.leftUnitorInv p₁.eval₁)))))) =
    B.vcomp (B.assocHom g₂ f₂ p₂.eval₁) (B.vcomp (B.hcomp ι Φ) (B.assocInv g₁ f₁ p₁.eval₁))
  dsimp only [lift2]
  rw [← B.id_vcomp Φ, ← B.interchange, ← B.id_vcomp Φ, ← B.interchange]
  -- Use s2_hcomp_lift21_cons1_right's bottom cancellation on both top and bottom!
  have hBot :
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₁ f₁)) (B.leftUnitorHom p₁.eval₁))
        (B.vcomp (B.assocHom (B.comp₁ g₁ f₁) (B.id₁ x₁) p₁.eval₁)
          (B.vcomp (B.hcomp (B.assocInv g₁ f₁ (B.id₁ x₁)) (B.id₂ p₁.eval₁))
            (B.vcomp (B.assocInv g₁ (B.comp₁ f₁ (B.id₁ x₁)) p₁.eval₁)
              (B.hcomp (B.id₂ g₁)
                (B.vcomp (B.assocInv f₁ (B.id₁ x₁) p₁.eval₁)
                  (B.hcomp (B.id₂ f₁) (B.leftUnitorInv p₁.eval₁))))))) =
      B.assocInv g₁ f₁ p₁.eval₁ := by
    have h := s2_hcomp_lift21_cons1_right B (B.id₂ (B.comp₁ g₁ f₁)) ((strictifyBicat B).id₂ p₁)
    dsimp only [strictifyBicat, lift21, BicatPath1.evalCompHom, BicatPath1.evalCompInv] at h
    rw [B.hcomp_id, B.id_vcomp, B.hcomp_id, B.id_vcomp] at h
    simp only [B.vcomp_assoc] at h
    exact h
  have hTop :
      B.vcomp
        (B.hcomp (B.id₂ g₂) (B.vcomp (B.hcomp (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁)))
        (B.vcomp (B.assocHom g₂ (B.comp₁ f₂ (B.id₁ x₁)) p₂.eval₁)
          (B.vcomp (B.hcomp (B.assocHom g₂ f₂ (B.id₁ x₁)) (B.id₂ p₂.eval₁))
            (B.vcomp (B.assocInv (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)
              (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorInv p₂.eval₁))))) =
      B.assocHom g₂ f₂ p₂.eval₁ := by
    have hP := B.pentagon g₂ f₂ (B.id₁ x₁) p₂.eval₁
    have hSp : B.hcomp (B.id₂ g₂) (B.vcomp (B.hcomp (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁)) =
        B.vcomp (B.hcomp (B.id₂ g₂) (B.hcomp (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)))
          (B.hcomp (B.id₂ g₂) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp]
    simp only [B.vcomp_assoc]
    have hA : B.vcomp (B.hcomp (B.id₂ g₂) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁))
        (B.vcomp (B.assocHom g₂ (B.comp₁ f₂ (B.id₁ x₁)) p₂.eval₁)
          (B.vcomp (B.hcomp (B.assocHom g₂ f₂ (B.id₁ x₁)) (B.id₂ p₂.eval₁))
            (B.assocInv (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁))) =
        B.assocHom g₂ f₂ (B.comp₁ (B.id₁ x₁) p₂.eval₁) := by
      have h1 := congrArg (fun t => B.vcomp t (B.assocInv (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)) hP
      simp only [B.vcomp_assoc] at h1
      rw [B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1
    have hA' := congrArg (fun t => B.vcomp t (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorInv p₂.eval₁))) hA
    simp only [B.vcomp_assoc] at hA'
    rw [hA']
    have hNat := B.assoc_natural (B.id₂ g₂) (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)
    rw [B.hcomp_id] at hNat
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ g₂) _), hNat, B.vcomp_assoc,
        B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id]
  have hMid :
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorHom p₂.eval₁))
        (B.vcomp (B.assocHom (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)
          (B.hcomp (B.hcomp ι (B.id₂ (B.id₁ x₁))) Φ)) =
      B.vcomp (B.hcomp ι Φ)
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₁ f₁)) (B.leftUnitorHom p₁.eval₁))
          (B.assocHom (B.comp₁ g₁ f₁) (B.id₁ x₁) p₁.eval₁)) := by
    rw [← B.assoc_natural ι (B.id₂ (B.id₁ x₁)) Φ,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) _), B.interchange, B.id_vcomp,
        ← B.leftUnitor_natural Φ, ← B.vcomp_id ι, ← B.interchange, B.vcomp_assoc, B.vcomp_id]
  have hCanc :
      B.vcomp (B.assocInv (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorInv p₂.eval₁))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorHom p₂.eval₁))
            (B.assocHom (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁))) =
      B.id₂ _ := by
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) _), B.interchange, B.id_vcomp,
        B.leftUnitor_inv_hom, B.hcomp_id, B.id_vcomp, B.assoc_inv_hom]
  have hCanc' := congrArg (fun t => B.vcomp t
    (B.vcomp (B.hcomp (B.hcomp ι (B.id₂ (B.id₁ x₁))) Φ)
      (B.vcomp (B.hcomp (B.assocInv g₁ f₁ (B.id₁ x₁)) (B.id₂ p₁.eval₁))
        (B.vcomp (B.assocInv g₁ (B.comp₁ f₁ (B.id₁ x₁)) p₁.eval₁)
          (B.hcomp (B.id₂ g₁)
            (B.vcomp (B.assocInv f₁ (B.id₁ x₁) p₁.eval₁)
              (B.hcomp (B.id₂ f₁) (B.leftUnitorInv p₁.eval₁)))))))) hCanc
  simp only [B.vcomp_assoc, B.id_vcomp] at hCanc'
  calc
    _ = B.vcomp
          (B.vcomp
            (B.hcomp (B.id₂ g₂) (B.vcomp (B.hcomp (B.id₂ f₂) (B.leftUnitorHom p₂.eval₁)) (B.assocHom f₂ (B.id₁ x₁) p₂.eval₁)))
            (B.vcomp (B.assocHom g₂ (B.comp₁ f₂ (B.id₁ x₁)) p₂.eval₁)
              (B.vcomp (B.hcomp (B.assocHom g₂ f₂ (B.id₁ x₁)) (B.id₂ p₂.eval₁))
                (B.vcomp (B.assocInv (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)
                  (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorInv p₂.eval₁))))))
          (B.vcomp
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g₂ f₂)) (B.leftUnitorHom p₂.eval₁))
              (B.vcomp (B.assocHom (B.comp₁ g₂ f₂) (B.id₁ x₁) p₂.eval₁)
                (B.hcomp (B.hcomp ι (B.id₂ (B.id₁ x₁))) Φ)))
            (B.vcomp (B.hcomp (B.assocInv g₁ f₁ (B.id₁ x₁)) (B.id₂ p₁.eval₁))
              (B.vcomp (B.assocInv g₁ (B.comp₁ f₁ (B.id₁ x₁)) p₁.eval₁)
                (B.hcomp (B.id₂ g₁)
                  (B.vcomp (B.assocInv f₁ (B.id₁ x₁) p₁.eval₁)
                    (B.hcomp (B.id₂ f₁) (B.leftUnitorInv p₁.eval₁))))))) := by
      simp only [B.vcomp_assoc]
      rw [hCanc']
      have hSw : B.vcomp (B.hcomp (B.hcomp ι (B.id₂ (B.id₁ x₁))) (B.id₂ p₂.eval₁)) (B.hcomp (B.assocInv g₁ f₁ (B.id₁ x₁)) Φ) =
          B.vcomp (B.hcomp (B.hcomp ι (B.id₂ (B.id₁ x₁))) Φ) (B.hcomp (B.assocInv g₁ f₁ (B.id₁ x₁)) (B.id₂ p₁.eval₁)) := by
        rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id]
      rw [← B.vcomp_assoc (B.hcomp (B.hcomp ι _) _), hSw, B.vcomp_assoc]
    _ = B.vcomp (B.assocHom g₂ f₂ p₂.eval₁) (B.vcomp (B.hcomp ι Φ) (B.assocInv g₁ f₁ p₁.eval₁)) := by
      rw [hTop, hMid]; simp only [B.vcomp_assoc]; rw [hBot]
    _ = _ := by rw [B.id_vcomp, B.id_vcomp]

private theorem s2_hcomp_lift23_right (B : Bicategory)
    {x₀ x₁ x₂ x₃ x₄ x₅ : B.Obj}
    {h : B.Hom x₄ x₅} {g : B.Hom x₃ x₄} {f : B.Hom x₁ x₃}
    {k : B.Hom x₂ x₅} {u : B.Hom x₁ x₂}
    {p₁ p₂ : BicatPath1 B x₀ x₁}
    (m : B.Hom2 (B.comp₁ k u) (B.comp₁ h (B.comp₁ g f)))
    (Φ : (strictifyBicat B).Hom2 p₁ p₂) :
    (strictifyBicat B).hcomp (lift23 B m) Φ =
    B.vcomp (B.hcomp (B.id₂ h) (B.assocHom g f p₂.eval₁))
      (B.vcomp (B.assocHom h (B.comp₁ g f) p₂.eval₁)
        (B.vcomp (B.hcomp m Φ) (B.assocInv k u p₁.eval₁))) := by
  -- Factor lift23 B m as S.vcomp (lift23_id) (lift21) — or directly:
  -- lift23 B m = B.vcomp (r3Inv B h g f) (B.vcomp m (r2Hom B k u))
  -- Notice lift23 B m = S.vcomp (B.vcomp (r3Inv B h g f) (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f)))) (lift21 B m)!
  -- Even simpler: compute directly from s2_hcomp_lift21_cons1_right + r3Inv cancellation!
  let u3 : (strictifyBicat B).Hom2 (.cons (B.comp₁ h (B.comp₁ g f)) .nil) (.cons h (.cons g (.cons f .nil))) :=
    B.vcomp (r3Inv B h g f) (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f)))
  have hFac : lift23 B m = (strictifyBicat B).vcomp u3 (lift21 B m) := by
    change B.vcomp (r3Inv B h g f) (B.vcomp m (r2Hom B k u)) =
      B.vcomp (B.vcomp (r3Inv B h g f) (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f))))
        (B.vcomp (B.hcomp m (B.id₂ (B.id₁ x₁))) (B.assocInv k u (B.id₁ x₁)))
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (r3Inv B h g f))
    rw [← B.vcomp_assoc (B.rightUnitorHom _), ← B.rightUnitor_natural m, B.vcomp_assoc]
    apply congrArg (B.vcomp m)
    dsimp only [r2Hom]
    rw [← B.rightUnitor_comp k u, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id]
  have hS := (strictifyBicat B).interchange u3 (lift21 B m) ((strictifyBicat B).id₂ p₂) Φ
  rw [(strictifyBicat B).id_vcomp] at hS
  rw [hFac, ← hS, s2_hcomp_lift21_cons1_right B m Φ]
  dsimp only [strictifyBicat, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁, u3]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ h) (B.assocHom g f p₂.eval₁))]
  apply congrArg (fun t => B.vcomp t (B.vcomp (B.hcomp m Φ) (B.assocInv k u p₁.eval₁)))
  -- Pure coherence in B on (h, g, f, p₂.eval₁)!
  have hSp3 : B.hcomp (B.vcomp (r3Inv B h g f) (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f)))) (B.id₂ p₂.eval₁) =
      B.vcomp (B.hcomp (r3Inv B h g f) (B.id₂ p₂.eval₁)) (B.hcomp (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f))) (B.id₂ p₂.eval₁)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hSp3]
  have hTri := B.triangle (B.comp₁ h (B.comp₁ g f)) p₂.eval₁
  have hT1 : B.vcomp (B.hcomp (B.rightUnitorHom (B.comp₁ h (B.comp₁ g f))) (B.id₂ p₂.eval₁))
      (B.vcomp (B.assocInv (B.comp₁ h (B.comp₁ g f)) (B.id₁ x₁) p₂.eval₁)
        (B.hcomp (B.id₂ (B.comp₁ h (B.comp₁ g f))) (B.leftUnitorInv p₂.eval₁))) =
      B.id₂ (B.comp₁ (B.comp₁ h (B.comp₁ g f)) p₂.eval₁) := by
    have h1 := congrArg (fun t => B.vcomp t (B.vcomp (B.assocInv (B.comp₁ h (B.comp₁ g f)) (B.id₁ x₁) p₂.eval₁)
      (B.hcomp (B.id₂ (B.comp₁ h (B.comp₁ g f))) (B.leftUnitorInv p₂.eval₁)))) hTri.symm
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (B.assocHom _ _ _), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id] at h1
    exact h1
  simp only [B.vcomp_assoc]
  rw [hT1, B.vcomp_id]
  -- Now: (... ∘ assocHom h (g (f id)) p₂ ∘ (r3Inv B h g f ⋆ id p₂)) = (id h ⋆ assocHom g f p₂) ∘ assocHom h (g f) p₂
  dsimp only [r3Inv]
  rw [← B.assoc_natural (B.id₂ h) (B.hcomp (B.id₂ g) (B.rightUnitorInv f)) (B.id₂ p₂.eval₁),
      ← B.vcomp_assoc (B.hcomp (B.id₂ h) _), B.interchange, B.id_vcomp]
  apply congrArg (fun t => B.vcomp (B.hcomp (B.id₂ h) t) (B.assocHom h (B.comp₁ g f) p₂.eval₁))
  rw [B.vcomp_assoc, ← B.assoc_natural (B.id₂ g) (B.rightUnitorInv f) (B.id₂ p₂.eval₁),
      ← B.vcomp_assoc (B.hcomp (B.id₂ g) _), B.interchange, B.id_vcomp]
  have hTf := B.triangle f p₂.eval₁
  have h1 := congrArg (fun t => B.vcomp t (B.hcomp (B.rightUnitorInv f) (B.id₂ p₂.eval₁))) hTf
  rw [B.interchange, B.id_vcomp, B.rightUnitor_hom_inv, B.hcomp_id] at h1
  rw [h1, B.hcomp_id, B.id_vcomp]

theorem s2_lift23_comp_of_bicat (B : Bicategory)
    {x₁ x₂ x₃ y₁ y₂ y₂' y₃ y₄ y₅ : B.Obj}
    {a₁ : B.Hom x₁ y₁} {a₂ : B.Hom x₂ y₃} {a₃ : B.Hom x₃ y₅}
    {w₁ : B.Hom x₁ x₂} {w₂ : B.Hom x₂ x₃} {w₁₂ : B.Hom x₁ x₃}
    {b₁ : B.Hom y₂ y₃} {b₂ : B.Hom y₄ y₅} {b₁' : B.Hom y₂' y₄} {b₁₂ : B.Hom y₂' y₅}
    {c₁ : B.Hom y₁ y₂} {c₂ : B.Hom y₃ y₄} {c₂' : B.Hom y₂ y₂'} {c₁₂ : B.Hom y₁ y₂'}
    (pComp : B.Hom2 (B.comp₁ w₂ w₁) w₁₂)
    (φ_g : B.Hom2 (B.comp₁ b₂ b₁') b₁₂) (φ_f' : B.Hom2 (B.comp₁ c₂' c₁) c₁₂)
    (ι : B.Hom2 (B.comp₁ c₂ b₁) (B.comp₁ b₁' c₂'))
    (n₁ : B.Hom2 (B.comp₁ a₂ w₁) (B.comp₁ b₁ (B.comp₁ c₁ a₁)))
    (n₂ : B.Hom2 (B.comp₁ a₃ w₂) (B.comp₁ b₂ (B.comp₁ c₂ a₂)))
    (n₁₂ : B.Hom2 (B.comp₁ a₃ w₁₂) (B.comp₁ b₁₂ (B.comp₁ c₁₂ a₁)))
    (hBicat :
      B.vcomp n₁₂ (B.hcomp (B.id₂ a₃) pComp) =
      B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
          (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
            (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
                    (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
                      (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
                        (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
                          (B.assocInv a₃ w₂ w₁))))))))))) :
    let S := strictifyBicat B
    let lhs1 : S.Hom2 (.cons a₃ (.cons w₂ (.cons w₁ .nil))) (.cons a₃ (.cons w₁₂ .nil)) :=
      S.hcomp (S.id₂ (.cons a₃ .nil)) (lift21 B pComp)
    let rhs1 : S.Hom2 (.cons a₃ (.cons w₂ (.cons w₁ .nil))) (.cons b₂ (.cons c₂ (.cons a₂ (.cons w₁ .nil)))) :=
      S.hcomp (lift23 B n₂) (S.id₂ (.cons w₁ .nil))
    let rhs2 : S.Hom2 (.cons b₂ (.cons c₂ (.cons a₂ (.cons w₁ .nil)))) (.cons b₂ (.cons c₂ (.cons b₁ (.cons c₁ (.cons a₁ .nil))))) :=
      S.hcomp (S.id₂ (.cons b₂ (.cons c₂ .nil))) (lift23 B n₁)
    let rhs3a : S.Hom2 (.cons b₂ (.cons c₂ (.cons b₁ (.cons c₁ .nil)))) (.cons b₂ (.cons b₁' (.cons c₂' (.cons c₁ .nil)))) :=
      S.hcomp (S.id₂ (.cons b₂ .nil)) (S.hcomp (lift2 B ι) (S.id₂ (.cons c₁ .nil)))
    let rhs3b : S.Hom2 (.cons b₂ (.cons b₁' (.cons c₂' (.cons c₁ .nil)))) (.cons b₁₂ (.cons c₁₂ .nil)) :=
      S.hcomp (lift21 B φ_g) (lift21 B φ_f')
    let rhs3 : S.Hom2 (.cons b₂ (.cons c₂ (.cons b₁ (.cons c₁ (.cons a₁ .nil))))) (.cons b₁₂ (.cons c₁₂ (.cons a₁ .nil))) :=
      S.hcomp (S.vcomp rhs3b rhs3a) (S.id₂ (.cons a₁ .nil))
    S.vcomp (lift23 B n₁₂) lhs1 = S.vcomp rhs3 (S.vcomp rhs2 rhs1) := by
  intro S lhs1 rhs1 rhs2 rhs3a rhs3b rhs3
  -- Clean direct form of LHS and RHS:
  have hId_c : ∀ {u v : B.Obj} (f : B.Hom u v), S.id₂ (.cons f .nil) = lift1 B (B.id₂ f) := by
    intro u v f
    change B.id₂ (B.comp₁ f (B.id₁ u)) = B.hcomp (B.id₂ f) (B.id₂ (B.id₁ u))
    exact (B.hcomp_id f (B.id₁ u)).symm
  have hLHS :
      S.vcomp (lift23 B n₁₂) lhs1 =
      B.vcomp (r3Inv B b₁₂ c₁₂ a₁)
        (B.vcomp (B.vcomp n₁₂ (B.hcomp (B.id₂ a₃) pComp))
          (B.hcomp (B.id₂ a₃) (B.hcomp (B.id₂ w₂) (B.rightUnitorHom w₁)))) := by
    dsimp only [lhs1]
    rw [hId_c a₃, strictifyBicat_hcomp_cons1_left]
    change B.vcomp (B.vcomp (r3Inv B b₁₂ c₁₂ a₁) (B.vcomp n₁₂ (r2Hom B a₃ w₁₂)))
        (B.hcomp (B.id₂ a₃) (lift21 B pComp)) = _
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (r3Inv B b₁₂ c₁₂ a₁))
    apply congrArg (B.vcomp n₁₂)
    dsimp only [r2Hom, lift21]
    rw [B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.rightUnitorHom w₁₂),
        ← B.rightUnitor_natural pComp, B.vcomp_assoc, ← B.rightUnitor_comp w₂ w₁,
        B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id, B.interchange, B.id_vcomp]
  -- Now expand RHS in B!
  have hR1 :
      rhs1 =
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ (B.comp₁ w₁ (B.id₁ x₁))))
        (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) (B.comp₁ w₁ (B.id₁ x₁)))
          (B.vcomp (B.hcomp n₂ (B.id₂ (B.comp₁ w₁ (B.id₁ x₁))))
            (B.assocInv a₃ w₂ (B.comp₁ w₁ (B.id₁ x₁))))) :=
    s2_hcomp_lift23_right B n₂ (S.id₂ (.cons w₁ .nil))
  have hR2 :
      rhs2 =
      B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (lift23 B n₁)) := by
    dsimp only [rhs2]
    have hSplit : S.id₂ (.cons b₂ (.cons c₂ .nil)) =
        S.hcomp (S.id₂ (.cons b₂ .nil)) (S.id₂ (.cons c₂ .nil)) :=
      (S.hcomp_id (.cons b₂ .nil) (.cons c₂ .nil)).symm
    have hA := S.hcomp_assoc (S.id₂ (.cons b₂ .nil)) (S.id₂ (.cons c₂ .nil)) (lift23 B n₁)
    change S.vcomp (S.id₂ _) (S.hcomp (S.hcomp (S.id₂ (.cons b₂ .nil)) (S.id₂ (.cons c₂ .nil))) (lift23 B n₁)) =
      S.vcomp (S.hcomp (S.id₂ (.cons b₂ .nil)) (S.hcomp (S.id₂ (.cons c₂ .nil)) (lift23 B n₁))) (S.id₂ _) at hA
    rw [S.id_vcomp, S.vcomp_id] at hA
    rw [hSplit, hA, hId_c b₂, strictifyBicat_hcomp_cons1_left,
        hId_c c₂, strictifyBicat_hcomp_cons1_left]
  have hR3 :
      rhs3 =
      B.vcomp
        (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ (B.comp₁ a₁ (B.id₁ x₁)))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ (B.comp₁ a₁ (B.id₁ x₁))))
            (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ (B.comp₁ a₁ (B.id₁ x₁)))))))
        (B.hcomp (B.id₂ b₂)
          (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ (B.comp₁ a₁ (B.id₁ x₁))))
            (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ (B.comp₁ a₁ (B.id₁ x₁)))))
              (B.assocInv c₂ b₁ (B.comp₁ c₁ (B.comp₁ a₁ (B.id₁ x₁))))))) := by
    dsimp only [rhs3]
    have hInt := S.interchange rhs3b rhs3a (S.id₂ (.cons a₁ .nil)) (S.id₂ (.cons a₁ .nil))
    rw [S.id_vcomp] at hInt
    rw [← hInt]
    refine congr (congrArg B.vcomp ?_) ?_
    · dsimp only [rhs3b]
      have hA := S.hcomp_assoc (lift21 B φ_g) (lift21 B φ_f') (S.id₂ (.cons a₁ .nil))
      change S.vcomp (S.id₂ _) (S.hcomp (S.hcomp (lift21 B φ_g) (lift21 B φ_f')) (S.id₂ (.cons a₁ .nil))) =
        S.vcomp (S.hcomp (lift21 B φ_g) (S.hcomp (lift21 B φ_f') (S.id₂ (.cons a₁ .nil)))) (S.id₂ _) at hA
      rw [S.id_vcomp, S.vcomp_id] at hA
      rw [hA, s2_hcomp_lift21_cons1_right B φ_g _, s2_hcomp_lift21_cons1_right B φ_f' _]
      have hSp : B.hcomp φ_g (B.vcomp (B.hcomp φ_f' (B.id₂ (B.comp₁ a₁ (B.id₁ x₁)))) (B.assocInv c₂' c₁ (B.comp₁ a₁ (B.id₁ x₁)))) =
          B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ (B.comp₁ a₁ (B.id₁ x₁))))) (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ (B.comp₁ a₁ (B.id₁ x₁)))) := by
        rw [B.interchange, B.vcomp_id]
      rw [hSp]; simp only [B.vcomp_assoc]; rfl
    · dsimp only [rhs3a]
      have hA1 := S.hcomp_assoc (S.id₂ (.cons b₂ .nil)) (S.hcomp (lift2 B ι) (S.id₂ (.cons c₁ .nil))) (S.id₂ (.cons a₁ .nil))
      change S.vcomp (S.id₂ _) (S.hcomp (S.hcomp (S.id₂ (.cons b₂ .nil)) (S.hcomp (lift2 B ι) (S.id₂ (.cons c₁ .nil)))) (S.id₂ (.cons a₁ .nil))) =
        S.vcomp (S.hcomp (S.id₂ (.cons b₂ .nil)) (S.hcomp (S.hcomp (lift2 B ι) (S.id₂ (.cons c₁ .nil))) (S.id₂ (.cons a₁ .nil)))) (S.id₂ _) at hA1
      rw [S.id_vcomp, S.vcomp_id] at hA1
      have hA2 := S.hcomp_assoc (lift2 B ι) (S.id₂ (.cons c₁ .nil)) (S.id₂ (.cons a₁ .nil))
      change S.vcomp (S.id₂ _) (S.hcomp (S.hcomp (lift2 B ι) (S.id₂ (.cons c₁ .nil))) (S.id₂ (.cons a₁ .nil))) =
        S.vcomp (S.hcomp (lift2 B ι) (S.hcomp (S.id₂ (.cons c₁ .nil)) (S.id₂ (.cons a₁ .nil)))) (S.id₂ _) at hA2
      rw [S.id_vcomp, S.vcomp_id] at hA2
      rw [hA1, hId_c b₂, strictifyBicat_hcomp_cons1_left, hA2, s2_hcomp_lift2_left B ι _]
      have hC1 : S.hcomp (S.id₂ (.cons c₁ .nil)) (S.id₂ (.cons a₁ .nil)) =
          B.id₂ (B.comp₁ c₁ (B.comp₁ a₁ (B.id₁ x₁))) := by
        rw [S.hcomp_id]
      rw [hC1]
  -- Now substitute hLHS, hR1, hR2, hR3 and push rightUnitorInv a₁ / rightUnitorHom w₁ through hBicat!
  rw [hLHS, hR1, hR2, hR3, hBicat]
  -- Push r3Inv B b₁₂ c₁₂ a₁ from the left to the right of the entire 12-step RHS using naturality of assoc/hcomp!
  let a₁' := B.comp₁ a₁ (B.id₁ x₁)
  let w₁' := B.comp₁ w₁ (B.id₁ x₁)
  let ruA : B.Hom2 a₁ a₁' := B.rightUnitorInv a₁
  let ruW : B.Hom2 w₁' w₁ := B.rightUnitorHom w₁
  -- Naturality of the top 6 steps w.r.t. ruA : a₁ ⟹ a₁'
  have hPushA :
      B.vcomp (r3Inv B b₁₂ c₁₂ a₁)
        (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
            (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
              (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
                  (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))))))) =
      B.vcomp
        (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁')))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁'))
            (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁')))))
        (B.vcomp
          (B.hcomp (B.id₂ b₂)
            (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁'))
              (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁')))
                (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁')))))
          (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (r3Inv B b₁ c₁ a₁)))) := by
    dsimp only [r3Inv]
    simp only [B.vcomp_assoc]
    -- Step A1: (id b₁₂ ⋆ (id c₁₂ ⋆ ruA)) ∘ (φ_g ⋆ (φ_f' ⋆ id a₁)) = (φ_g ⋆ (φ_f' ⋆ id a₁')) ∘ (id (b₂ b₁') ⋆ (id (c₂' c₁) ⋆ ruA))
    have hA1 : B.vcomp (B.hcomp (B.id₂ b₁₂) (B.hcomp (B.id₂ c₁₂) ruA)) (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁))) =
        B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁'))) (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.hcomp (B.id₂ (B.comp₁ c₂' c₁)) ruA)) := by
      rw [B.interchange, B.interchange, B.interchange, B.interchange,
          B.id_vcomp, B.vcomp_id, B.id_vcomp, B.vcomp_id, B.id_vcomp, B.vcomp_id]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₁₂) _), hA1, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁'))))
    -- Step A2: assocInv_natural on (id c₂', id c₁, ruA)
    have hA2 : B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.hcomp (B.id₂ (B.comp₁ c₂' c₁)) ruA))
        (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁)) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁'))
          (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.hcomp (B.id₂ c₂') (B.hcomp (B.id₂ c₁) ruA))) := by
      rw [B.interchange, B.interchange, B.id_vcomp]
      have h := B.assocInv_natural (B.id₂ c₂') (B.id₂ c₁) ruA
      rw [B.hcomp_id] at h; rw [h]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) _), hA2, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁')))
    -- Step A3: assocInv_natural on (id b₂, id b₁', id c₂' ⋆ (id c₁ ⋆ ruA))
    have hA3 : B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.hcomp (B.id₂ c₂') (B.hcomp (B.id₂ c₁) ruA)))
        (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁))) =
        B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁')))
          (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ b₁') (B.hcomp (B.id₂ c₂') (B.hcomp (B.id₂ c₁) ruA)))) := by
      have h := B.assocInv_natural (B.id₂ b₂) (B.id₂ b₁') (B.hcomp (B.id₂ c₂') (B.hcomp (B.id₂ c₁) ruA))
      rw [B.hcomp_id] at h; exact h
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) _), hA3, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁'))))
    -- Everything inside B.hcomp (B.id₂ b₂) (...)!
    have hPack : ∀ {u₁ u₂ u₃ : B.Hom x₁ y₄} (f : B.Hom2 u₂ u₃) (g : B.Hom2 u₁ u₂),
        B.vcomp (B.hcomp (B.id₂ b₂) f) (B.hcomp (B.id₂ b₂) g) = B.hcomp (B.id₂ b₂) (B.vcomp f g) := by
      intro _ _ _ f g; rw [B.interchange, B.id_vcomp]
    repeat rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₂) _), hPack]
    rw [hPack, hPack]
    apply congrArg (B.hcomp (B.id₂ b₂))
    simp only [B.vcomp_assoc]
    have hA4 := B.assoc_natural (B.id₂ b₁') (B.id₂ c₂') (B.hcomp (B.id₂ c₁) ruA)
    rw [B.hcomp_id] at hA4
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₁') _), hA4, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁')))
    have hA5 : B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₁' c₂')) (B.hcomp (B.id₂ c₁) ruA)) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))) =
        B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁'))) (B.hcomp (B.id₂ (B.comp₁ c₂ b₁)) (B.hcomp (B.id₂ c₁) ruA)) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ b₁' c₂')) _), hA5, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁'))))
    have hA6 := B.assocInv_natural (B.id₂ c₂) (B.id₂ b₁) (B.hcomp (B.id₂ c₁) ruA)
    rw [B.hcomp_id] at hA6; exact hA6
  -- Naturality of the bottom 4 steps w.r.t. ruW : w₁' ⟹ w₁
  have hPushW :
      B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.hcomp (B.id₂ a₂) ruW)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁'))
          (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁')
            (B.vcomp (B.hcomp n₂ (B.id₂ w₁'))
              (B.assocInv a₃ w₂ w₁')))) =
      B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
        (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
          (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
            (B.vcomp (B.assocInv a₃ w₂ w₁)
              (B.hcomp (B.id₂ a₃) (B.hcomp (B.id₂ w₂) ruW))))) := by
    have hW1 : B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.hcomp (B.id₂ a₂) ruW)))
        (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁')) =
        B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
          (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ (B.comp₁ c₂ a₂)) ruW)) := by
      rw [B.interchange, B.interchange, B.id_vcomp]
      have h := B.assoc_natural (B.id₂ c₂) (B.id₂ a₂) ruW
      rw [B.hcomp_id] at h; rw [h]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₂) _), hW1, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁)))
    have hW2 := B.assoc_natural (B.id₂ b₂) (B.id₂ (B.comp₁ c₂ a₂)) ruW
    rw [B.hcomp_id] at hW2
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₂) _), hW2, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁))
    have hW3 : B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ (B.comp₁ c₂ a₂))) ruW) (B.hcomp n₂ (B.id₂ w₁')) =
        B.vcomp (B.hcomp n₂ (B.id₂ w₁)) (B.hcomp (B.id₂ (B.comp₁ a₃ w₂)) ruW) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ _) _), hW3, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp n₂ (B.id₂ w₁)))
    have hW4 := B.assocInv_natural (B.id₂ a₃) (B.id₂ w₂) ruW
    rw [B.hcomp_id] at hW4; exact hW4
  -- Combine hPushA and hPushW!
  have hL_grp :
      B.vcomp (r3Inv B b₁₂ c₁₂ a₁)
        (B.vcomp
          (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
              (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
                    (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))
                      (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
                        (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
                          (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
                            (B.vcomp (B.hcomp n₂ (B.id₂ w₁)) (B.assocInv a₃ w₂ w₁)))))))))))
          (B.hcomp (B.id₂ a₃) (B.hcomp (B.id₂ w₂) ruW))) =
      B.vcomp
        (B.vcomp (r3Inv B b₁₂ c₁₂ a₁)
          (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁)))
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁))
              (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁)))
                (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁)))
                  (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁))))
                    (B.hcomp (B.id₂ b₂) (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁)))))))))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
          (B.vcomp (B.hcomp (B.id₂ b₂) (B.assocHom c₂ a₂ w₁))
            (B.vcomp (B.assocHom b₂ (B.comp₁ c₂ a₂) w₁)
              (B.vcomp (B.hcomp n₂ (B.id₂ w₁))
                (B.vcomp (B.assocInv a₃ w₂ w₁)
                  (B.hcomp (B.id₂ a₃) (B.hcomp (B.id₂ w₂) ruW))))))) := by
    simp only [B.vcomp_assoc]
  rw [hL_grp, hPushA, ← hPushW]
  change B.vcomp _ _ = B.vcomp _ (B.vcomp _ _)
  simp only [B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp φ_g (B.hcomp φ_f' (B.id₂ a₁'))))
  apply congrArg (B.vcomp (B.hcomp (B.id₂ (B.comp₁ b₂ b₁')) (B.assocInv c₂' c₁ a₁')))
  apply congrArg (B.vcomp (B.assocInv b₂ b₁' (B.comp₁ c₂' (B.comp₁ c₁ a₁'))))
  apply congrArg (B.vcomp (B.hcomp (B.id₂ b₂)
    (B.vcomp (B.assocHom b₁' c₂' (B.comp₁ c₁ a₁'))
      (B.vcomp (B.hcomp ι (B.id₂ (B.comp₁ c₁ a₁')))
        (B.assocInv c₂ b₁ (B.comp₁ c₁ a₁'))))))
  -- Finally, combine (id b₂ ⋆ (id c₂ ⋆ r3Inv)) ∘ (id b₂ ⋆ (id c₂ ⋆ n₁)) ∘ (id b₂ ⋆ (id c₂ ⋆ (id a₂ ⋆ ruW))) = id b₂ ⋆ (id c₂ ⋆ lift23 B n₁)!
  have hMid :
      B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (r3Inv B b₁ c₁ a₁)))
        (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) n₁))
          (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (B.hcomp (B.id₂ a₂) ruW)))) =
      B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (lift23 B n₁)) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rfl
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (r3Inv B b₁ c₁ a₁))),
      ← B.vcomp_assoc (B.vcomp (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (r3Inv B b₁ c₁ a₁))) _),
      B.vcomp_assoc (B.hcomp (B.id₂ b₂) (B.hcomp (B.id₂ c₂) (r3Inv B b₁ c₁ a₁))),
      hMid]

set_option maxHeartbeats 400000 in
theorem yonedaCompNatRaw_comp (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let bin₁ := binCompRaw T g₁ f₁
    let bin₂ := binCompRaw T g₂ f₂
    let bin₃ := binCompRaw T g₃ f₃
    let F_m₁ := y₂ T (T.comp₂ β₁ α₁)
    let F_m₂ := y₂ T (T.comp₂ β₂ α₂)
    let G_m₁ := D.comp₁ (G.whiskerR₂ (y₂ T β₁) (y₁ T f₂)) (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))
    let G_m₂ := D.comp₁ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃)) (G.whiskerL₂ (y₁ T g₂) (y₂ T α₂))
    let fMapCompRaw := D.vcomp
      (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
      (y₂_vcomp_hom T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
    let gMapCompRaw := D.vcomp
      (D.hcomp (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
        (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)))
      (D.vcomp (D.eqToHom₂ (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)))
        (D.vcomp (D.hcomp (D.id₂ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃)))
          (D.hcomp (G.interInv (y₂ T β₁) (y₂ T α₂))
            (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁)))))
          (D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)))))
    D.vcomp (yonedaCompNatRaw T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (D.hcomp (D.id₂ bin₃) fMapCompRaw) =
    D.vcomp (D.hcomp gMapCompRaw (D.id₂ bin₁))
      (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂ G_m₁ bin₁).symm)
        (D.vcomp (D.hcomp (D.id₂ G_m₂) (yonedaCompNatRaw T β₁ α₁))
          (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂ bin₂ F_m₁))
            (D.vcomp (D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁))
              (D.eqToHom₂ (D.assoc₁ bin₃ F_m₂ F_m₁).symm))))) := by
  intro G D bin₁ bin₂ bin₃ F_m₁ F_m₂ G_m₁ G_m₂ fMapCompRaw gMapCompRaw
  apply Diag3Cell.ext; intro z
  apply Strict2Mod.ext; intro x
  let B := T.hom z c
  let S := strictifyBicat B
  have hEq0 : ∀ {F₁ F₂ : Diag1Cell (gpsDiagData T) a c} {η₁ η₂ : Diag2Cell F₁ F₂}
      (h : η₁ = η₂), ((D.eqToHom₂ h).app z).app x = S.eqToHom₂ (congrArg (fun η => (η.app z).app x) h) :=
    fun h => diag_eqToHom₂_app_eq h z x
  -- Show fMapCompRaw at (z, x) is lift21 B pComp
  have hF_app : ((fMapCompRaw.app z).app x) =
      lift21 B (B.vcomp
        (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)) ((T.hom z a).id₂ (T.id₂ x)))
        ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁)).app x)) := by
    change B.vcomp
      (B.hcomp (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)) ((T.hom z a).id₂ (T.id₂ x)))
        (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g₁ f₁) x))))
      (B.vcomp (B.hcomp ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁)).app x) (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g₁ f₁) x))))
        (B.assocInv (T.comp₂ (T.comp₂ β₂ α₂) (T.id₂ x)) (T.comp₂ (T.comp₂ β₁ α₁) (T.id₂ x)) (B.id₁ (T.comp₁ (T.comp₁ g₁ f₁) x)))) = _
    dsimp only [lift21]
    erw [← B.vcomp_assoc, B.interchange, B.id_vcomp]; rfl
  -- Show G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁) at (z, x) is lift21 B φ_f'
  have hWL_app : (((G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)).app z).app x) =
      lift21 B (B.vcomp
        ((gpsCompL T z b c g₁).mapHom2 ((gpsCompL₂_vcomp_hom T z a b α₂ α₁).app x))
        ((gpsCompL T z b c g₁).mapCompHom (T.comp₂ α₂ (T.id₂ x)) (T.comp₂ α₁ (T.id₂ x)))) :=
    strictifyMap_lift21 (gpsCompL T z b c g₁) ((gpsCompL₂_vcomp_hom T z a b α₂ α₁).app x)
  -- Show G.interInv (y₂ T β₁) (y₂ T α₂) at (z, x) is lift2 B ι
  have hInt_app : (((G.interInv (y₂ T β₁) (y₂ T α₂)).app z).app x) =
      lift2 B ((gpsCompL₂ T z b c β₁).natInv (T.comp₂ α₂ (T.id₂ x))) :=
    strictifyPsNat_natInv_single' (gpsCompL₂ T z b c β₁) (T.comp₂ α₂ (T.id₂ x))
  -- Apply s2_lift23_comp_of_bicat to yonedaCompNatBicat_comp!
  let pComp := B.vcomp
    (T.comp₃ ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)) ((T.hom z a).id₂ (T.id₂ x)))
    ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁)).app x)
  let φ_g := (gpsCompL₂_vcomp_hom T z b c β₂ β₁).app (T.comp₁ f₃ x)
  let φ_f' := B.vcomp
    ((gpsCompL T z b c g₁).mapHom2 ((gpsCompL₂_vcomp_hom T z a b α₂ α₁).app x))
    ((gpsCompL T z b c g₁).mapCompHom (T.comp₂ α₂ (T.id₂ x)) (T.comp₂ α₁ (T.id₂ x)))
  let ι := (gpsCompL₂ T z b c β₁).natInv (T.comp₂ α₂ (T.id₂ x))
  let n₁ := yonedaCompNatBicat T z β₁ α₁ x
  let n₂ := yonedaCompNatBicat T z β₂ α₂ x
  let n₁₂ := yonedaCompNatBicat T z ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁) x
  have hMain := s2_lift23_comp_of_bicat B pComp φ_g φ_f' ι n₁ n₂ n₁₂
    (yonedaCompNatBicat_comp T z β₂ β₁ α₂ α₁ x)
  -- Match LHS and RHS with hMain
  let lhs1 := S.hcomp (S.id₂ (.cons (T.assoc₂ g₃ f₃ x) .nil)) (lift21 B pComp)
  let rhs1 := S.hcomp (lift23 B n₂) (S.id₂ (.cons ((gpsCompL₂ T z a c (T.comp₂ β₁ α₁)).app x) .nil))
  let rhs2 := S.hcomp
    (S.id₂ (.cons ((gpsCompL₂ T z b c β₂).app (T.comp₁ f₃ x))
      (.cons ((gpsCompL T z b c g₂).mapHom (T.comp₂ α₂ (T.id₂ x))) .nil)))
    (lift23 B n₁)
  let rhs3a := S.hcomp (S.id₂ (.cons ((gpsCompL₂ T z b c β₂).app (T.comp₁ f₃ x)) .nil))
    (S.hcomp (lift2 B ι)
      (S.id₂ (.cons ((gpsCompL T z b c g₁).mapHom (T.comp₂ α₁ (T.id₂ x))) .nil)))
  let rhs3b := S.hcomp (lift21 B φ_g) (lift21 B φ_f')
  let rhs3 := S.hcomp (S.vcomp rhs3b rhs3a) (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))
  have hLHS_eq :
      (((D.vcomp (yonedaCompNatRaw T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
        (D.hcomp (D.id₂ bin₃) fMapCompRaw)).app z).app x) =
      S.vcomp (lift23 B n₁₂) lhs1 := by
    change S.vcomp (lift23 B n₁₂) (S.hcomp (S.id₂ (.cons (T.assoc₂ g₃ f₃ x) .nil)) ((fMapCompRaw.app z).app x)) = _
    rw [hF_app]; rfl
  have hG_app : ((gMapCompRaw.app z).app x) = S.vcomp rhs3b rhs3a := by
    have hEq1 : (((D.eqToHom₂ (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))).app z).app x) =
        S.eqToHom₂ (congrArg (fun η => (η.app z).app x) (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) :=
      diag_eqToHom₂_app_eq (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)) z x
    have hEq2 : (((D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))).app z).app x) =
        S.eqToHom₂ (congrArg (fun η => (η.app z).app x) (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) :=
      diag_eqToHom₂_app_eq (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)) z x
    change S.vcomp
      (S.hcomp (lift21 B φ_g)
        (((G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)).app z).app x))
      (S.vcomp (((D.eqToHom₂ (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))).app z).app x)
        (S.vcomp
          (S.hcomp (S.id₂ (.cons (T.comp₂ β₂ (T.id₂ (T.comp₁ f₃ x))) .nil))
            (S.hcomp (((G.interInv (y₂ T β₁) (y₂ T α₂)).app z).app x)
              (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α₁ (T.id₂ x))) .nil))))
          (((D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))).app z).app x))) = _
    rw [hWL_app, hInt_app, hEq1, hEq2]
    change S.vcomp rhs3b (S.vcomp (S.id₂ _) (S.vcomp rhs3a (S.id₂ _))) = _
    exact congrArg (S.vcomp rhs3b) ((S.id_vcomp _).trans (S.vcomp_id rhs3a))
  have hRHS_eq :
      (((D.vcomp (D.hcomp gMapCompRaw (D.id₂ bin₁))
        (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂ G_m₁ bin₁).symm)
          (D.vcomp (D.hcomp (D.id₂ G_m₂) (yonedaCompNatRaw T β₁ α₁))
            (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂ bin₂ F_m₁))
              (D.vcomp (D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁))
                (D.eqToHom₂ (D.assoc₁ bin₃ F_m₂ F_m₁).symm)))))).app z).app x) =
      S.vcomp rhs3 (S.vcomp rhs2 rhs1) := by
    have hEq3 : (((D.eqToHom₂ (D.assoc₁ G_m₂ G_m₁ bin₁).symm).app z).app x) =
        S.eqToHom₂ (congrArg (fun η => (η.app z).app x) (D.assoc₁ G_m₂ G_m₁ bin₁).symm) :=
      diag_eqToHom₂_app_eq (D.assoc₁ G_m₂ G_m₁ bin₁).symm z x
    have hEq4 : (((D.eqToHom₂ (D.assoc₁ G_m₂ bin₂ F_m₁)).app z).app x) =
        S.eqToHom₂ (congrArg (fun η => (η.app z).app x) (D.assoc₁ G_m₂ bin₂ F_m₁)) :=
      diag_eqToHom₂_app_eq (D.assoc₁ G_m₂ bin₂ F_m₁) z x
    have hEq5 : (((D.eqToHom₂ (D.assoc₁ bin₃ F_m₂ F_m₁).symm).app z).app x) =
        S.eqToHom₂ (congrArg (fun η => (η.app z).app x) (D.assoc₁ bin₃ F_m₂ F_m₁).symm) :=
      diag_eqToHom₂_app_eq (D.assoc₁ bin₃ F_m₂ F_m₁).symm z x
    have hR3 : (((D.hcomp gMapCompRaw (D.id₂ bin₁)).app z).app x) = rhs3 := by
      change S.hcomp ((gMapCompRaw.app z).app x) (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil)) = rhs3
      rw [hG_app]; rfl
    have hR2 : (((D.hcomp (D.id₂ G_m₂) (yonedaCompNatRaw T β₁ α₁)).app z).app x) = rhs2 := by
      change S.hcomp (S.id₂ ((G_m₂.app z).app x)) (lift23 B n₁) = rhs2
      rfl
    have hR1 : (((D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁)).app z).app x) = rhs1 := by
      change S.hcomp (lift23 B n₂) (S.id₂ ((F_m₁.app z).app x)) = rhs1
      rfl
    change S.vcomp (((D.hcomp gMapCompRaw (D.id₂ bin₁)).app z).app x)
      (S.vcomp (((D.eqToHom₂ (D.assoc₁ G_m₂ G_m₁ bin₁).symm).app z).app x)
        (S.vcomp (((D.hcomp (D.id₂ G_m₂) (yonedaCompNatRaw T β₁ α₁)).app z).app x)
          (S.vcomp (((D.eqToHom₂ (D.assoc₁ G_m₂ bin₂ F_m₁)).app z).app x)
            (S.vcomp (((D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁)).app z).app x)
              (((D.eqToHom₂ (D.assoc₁ bin₃ F_m₂ F_m₁).symm).app z).app x))))) = _
    rw [hR3, hR2, hR1, hEq3, hEq4, hEq5]
    change S.vcomp rhs3 (S.vcomp (S.id₂ _) (S.vcomp rhs2 (S.vcomp (S.id₂ _) (S.vcomp rhs1 (S.id₂ _))))) = _
    exact congrArg (S.vcomp rhs3) ((S.id_vcomp _).trans (congrArg (S.vcomp rhs2) ((S.id_vcomp _).trans (S.vcomp_id rhs1))))
  exact hLHS_eq.trans (hMain.trans hRHS_eq.symm)

end YonedaCompLaws

end TriDHTT
