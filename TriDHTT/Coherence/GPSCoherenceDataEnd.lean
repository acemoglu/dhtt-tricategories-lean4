/-
  TriDHTT — Converse Gordon–Power–Street Coherence Theorem (Data Finalization)
  Final part of Section 2 (importing frozen `TriDHTT.Coherence.GPSCoherenceData`):
  - Part 4 Layer 3: `yonedaCompNat_comp` (lifting `yonedaCompNatRaw_comp` to `(st T).hom a c`)
  - Part 5: `yonedaCompInv`, `yonedaCompAdjFwd`, `yonedaCompAdj` (`χ`), and `def yonedaTrihomData`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSCoherenceData

set_option autoImplicit false

namespace TriDHTT

/-! ### Local conjugation & transport helpers -/

private theorem s2TransportHom_eq_comp (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a' b') :
    s2TransportHom C ha hb f = C.comp₁ (C.eqToHom₁ hb.symm) (C.comp₁ f (C.eqToHom₁ ha)) := by
  cases ha; cases hb
  change f = C.comp₁ (C.id₁ b) (C.comp₁ f (C.id₁ a))
  rw [C.comp₁_id, C.id_comp₁]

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

private theorem s2_conj_transport_inv (C : Strict2Cat) {a b a' b' : C.Obj}
    (ha : a = a') (hb : b = b')
    {f g : C.Hom a b} {f₀ g₀ : C.Hom a' b'}
    (hf : f = s2TransportHom C ha hb f₀) (hg : g = s2TransportHom C ha hb g₀)
    (Φ : C.Hom2 f g) (Φinv : C.Hom2 g f)
    (Ψ : C.Hom2 f₀ g₀) (Ψinv : C.Hom2 g₀ f₀)
    (hΦ : Φ = C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha hb Ψ) (C.eqToHom₂ hf)))
    (hΦinv : C.vcomp Φ Φinv = C.id₂ g)
    (hΨinv : C.vcomp Ψinv Ψ = C.id₂ f₀) :
    Φinv = C.vcomp (C.eqToHom₂ hf.symm) (C.vcomp (s2TransportHom2 C ha hb Ψinv) (C.eqToHom₂ hg)) := by
  cases ha; cases hb
  dsimp only [s2TransportHom, s2TransportHom2] at hf hg hΦ ⊢
  subst hf; subst hg
  change Φ = C.vcomp (C.id₂ g) (C.vcomp Ψ (C.id₂ f)) at hΦ
  rw [C.id_vcomp, C.vcomp_id] at hΦ
  change Φinv = C.vcomp (C.id₂ f) (C.vcomp Ψinv (C.id₂ g))
  rw [C.id_vcomp, C.vcomp_id]
  calc Φinv = C.vcomp (C.id₂ f) Φinv := (C.id_vcomp Φinv).symm
    _ = C.vcomp (C.vcomp Ψinv Ψ) Φinv := by rw [hΨinv]
    _ = C.vcomp Ψinv (C.vcomp Ψ Φinv) := C.vcomp_assoc _ _ _
    _ = C.vcomp Ψinv (C.vcomp Φ Φinv) := by rw [hΦ]
    _ = C.vcomp Ψinv (C.id₂ g) := by rw [hΦinv]
    _ = Ψinv := C.vcomp_id Ψinv

private theorem s2TransportHom2_of_eqToHom₁_fwd (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f₁ f₂ : C.Hom a b} {g₁ g₂ : C.Hom a' b'}
    (Φ : C.Hom2 f₁ f₂) (Ψ : C.Hom2 g₁ g₂)
    (h₁ : C.comp₁ (C.eqToHom₁ hb) g₁ = C.comp₁ f₁ (C.eqToHom₁ ha))
    (h₂ : C.comp₁ (C.eqToHom₁ hb) g₂ = C.comp₁ f₂ (C.eqToHom₁ ha))
    (hg₁ : g₁ = s2TransportHom C ha hb f₁) (hg₂ : g₂ = s2TransportHom C ha hb f₂)
    (H : C.vcomp (C.eqToHom₂ h₂) (C.whiskerL (C.eqToHom₁ hb) Ψ) =
         C.vcomp (C.whiskerR Φ (C.eqToHom₁ ha)) (C.eqToHom₂ h₁)) :
    Ψ = C.vcomp (C.eqToHom₂ hg₂.symm) (C.vcomp (s2TransportHom2 C ha hb Φ) (C.eqToHom₂ hg₁)) := by
  cases ha; cases hb
  have hPhi := s2TransportHom2_of_eqToHom₁_symm C rfl rfl Φ Ψ h₁ h₂ H
  dsimp only [s2TransportHom, s2TransportHom2] at hg₁ hg₂ hPhi ⊢
  subst hg₁; subst hg₂
  change Φ = C.vcomp (C.id₂ _) (C.vcomp Ψ (C.id₂ _)) at hPhi
  rw [C.id_vcomp, C.vcomp_id] at hPhi
  change Ψ = C.vcomp (C.id₂ _) (C.vcomp Φ (C.id₂ _))
  rw [C.id_vcomp, C.vcomp_id, hPhi]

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

private theorem gray_whiskerL_id_s2TransportHom (G : GrayCategory) {a b : G.Obj}
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    G.whiskerL₂ (G.id₁ b) α =
      s2TransportHom (G.hom a b) (G.id_comp₁ f₁) (G.id_comp₁ f₂) α := by
  let K := G.hom a b
  have h := G.id_whiskerL₂ α
  calc G.whiskerL₂ (G.id₁ b) α
      = K.comp₁ (K.id₁ _) (G.whiskerL₂ (G.id₁ b) α) := (K.id_comp₁ _).symm
    _ = K.comp₁ (K.comp₁ (K.eqToHom₁ (G.id_comp₁ f₂).symm) (K.eqToHom₁ (G.id_comp₁ f₂)))
          (G.whiskerL₂ (G.id₁ b) α) := by
        rw [K.eqToHom₁_trans]; rfl
    _ = K.comp₁ (K.eqToHom₁ (G.id_comp₁ f₂).symm)
          (K.comp₁ (K.eqToHom₁ (G.id_comp₁ f₂)) (G.whiskerL₂ (G.id₁ b) α)) := K.assoc₁ _ _ _
    _ = K.comp₁ (K.eqToHom₁ (G.id_comp₁ f₂).symm)
          (K.comp₁ α (K.eqToHom₁ (G.id_comp₁ f₁))) := by rw [h]
    _ = s2TransportHom K (G.id_comp₁ f₁) (G.id_comp₁ f₂) α := (s2TransportHom_eq_comp K _ _ α).symm

private theorem gray_interSrc_s2TransportHom_right (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ f₁' f₂' : G.Hom₁ a b}
    (hf₁ : f₁' = f₁) (hf₂ : f₂' = f₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    G.interSrc β (s2TransportHom (G.hom a b) hf₁ hf₂ α) =
      s2TransportHom (G.hom a c) (congrArg (G.comp₁ g₁) hf₁) (congrArg (G.comp₁ g₂) hf₂)
        (G.interSrc β α) := by
  cases hf₁; cases hf₂; rfl

private theorem gray_interTgt_s2TransportHom_right (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ f₁' f₂' : G.Hom₁ a b}
    (hf₁ : f₁' = f₁) (hf₂ : f₂' = f₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    G.interTgt β (s2TransportHom (G.hom a b) hf₁ hf₂ α) =
      s2TransportHom (G.hom a c) (congrArg (G.comp₁ g₁) hf₁) (congrArg (G.comp₁ g₂) hf₂)
        (G.interTgt β α) := by
  cases hf₁; cases hf₂; rfl

private theorem gray_inter_s2TransportHom_right (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ f₁' f₂' : G.Hom₁ a b}
    (hf₁ : f₁' = f₁) (hf₂ : f₂' = f₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    G.inter β (s2TransportHom (G.hom a b) hf₁ hf₂ α) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (gray_interTgt_s2TransportHom_right G hf₁ hf₂ β α).symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c) (congrArg (G.comp₁ g₁) hf₁) (congrArg (G.comp₁ g₂) hf₂)
            (G.inter β α))
          ((G.hom a c).eqToHom₂ (gray_interSrc_s2TransportHom_right G hf₁ hf₂ β α))) := by
  cases hf₁; cases hf₂
  dsimp only [s2TransportHom, s2TransportHom2]
  change G.inter β α = (G.hom a c).vcomp ((G.hom a c).id₂ _) ((G.hom a c).vcomp (G.inter β α) ((G.hom a c).id₂ _))
  rw [(G.hom a c).id_vcomp, (G.hom a c).vcomp_id]

private theorem gray_inter_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (hS : G.interSrc (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
            (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
        ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
            (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
        (G.whiskerR₂ (G.interSrc β α) (G.id₁ a)))
    (hT : G.interTgt (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
            (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
        ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
            (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
        (G.whiskerR₂ (G.interTgt β α) (G.id₁ a))) :
    G.inter (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hT.symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
                (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
            ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
                (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
            (G.whiskerR₃ (G.inter β α) (G.id₁ a)))
          ((G.hom a c).eqToHom₂ hS)) := by
  let K := G.hom a c
  let α' := G.whiskerR₂ α (G.id₁ a)
  let ha1 : G.comp₁ (G.comp₁ g₁ (G.id₁ b)) (G.comp₁ f₁ (G.id₁ a)) =
      G.comp₁ g₁ (G.comp₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))) :=
    G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))
  let hb1 : G.comp₁ (G.comp₁ g₂ (G.id₁ b)) (G.comp₁ f₂ (G.id₁ a)) =
      G.comp₁ g₂ (G.comp₁ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))) :=
    G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))
  let ha2 : G.comp₁ g₁ (G.comp₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))) =
      G.comp₁ g₁ (G.comp₁ f₁ (G.id₁ a)) :=
    congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))
  let hb2 : G.comp₁ g₂ (G.comp₁ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))) =
      G.comp₁ g₂ (G.comp₁ f₂ (G.id₁ a)) :=
    congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))
  let ha3 : G.comp₁ g₁ (G.comp₁ f₁ (G.id₁ a)) = G.comp₁ (G.comp₁ g₁ f₁) (G.id₁ a) :=
    (G.assoc₁ g₁ f₁ (G.id₁ a)).symm
  let hb3 : G.comp₁ g₂ (G.comp₁ f₂ (G.id₁ a)) = G.comp₁ (G.comp₁ g₂ f₂) (G.id₁ a) :=
    (G.assoc₁ g₂ f₂ (G.id₁ a)).symm
  -- Step 1: G.inter (G.whiskerR₂ β (G.id₁ b)) α' -> G.inter β (G.whiskerL₂ (G.id₁ b) α')
  have h1S : G.interSrc (G.whiskerR₂ β (G.id₁ b)) α' =
      s2TransportHom K ha1 hb1 (G.interSrc β (G.whiskerL₂ (G.id₁ b) α')) := by
    have hm := G.interSrc_whiskerMid β (G.id₁ b) α'
    calc G.interSrc (G.whiskerR₂ β (G.id₁ b)) α'
        = K.comp₁ (K.comp₁ (K.eqToHom₁ hb1.symm) (K.eqToHom₁ hb1))
            (G.interSrc (G.whiskerR₂ β (G.id₁ b)) α') := by
          rw [K.eqToHom₁_trans]; exact (K.id_comp₁ _).symm
      _ = K.comp₁ (K.eqToHom₁ hb1.symm)
            (K.comp₁ (K.eqToHom₁ hb1) (G.interSrc (G.whiskerR₂ β (G.id₁ b)) α')) := K.assoc₁ _ _ _
      _ = K.comp₁ (K.eqToHom₁ hb1.symm)
            (K.comp₁ (G.interSrc β (G.whiskerL₂ (G.id₁ b) α')) (K.eqToHom₁ ha1)) := by rw [hm]
      _ = s2TransportHom K ha1 hb1 (G.interSrc β (G.whiskerL₂ (G.id₁ b) α')) :=
          (s2TransportHom_eq_comp K ha1 hb1 _).symm
  have h1T : G.interTgt (G.whiskerR₂ β (G.id₁ b)) α' =
      s2TransportHom K ha1 hb1 (G.interTgt β (G.whiskerL₂ (G.id₁ b) α')) := by
    have hm := G.interTgt_whiskerMid β (G.id₁ b) α'
    calc G.interTgt (G.whiskerR₂ β (G.id₁ b)) α'
        = K.comp₁ (K.comp₁ (K.eqToHom₁ hb1.symm) (K.eqToHom₁ hb1))
            (G.interTgt (G.whiskerR₂ β (G.id₁ b)) α') := by
          rw [K.eqToHom₁_trans]; exact (K.id_comp₁ _).symm
      _ = K.comp₁ (K.eqToHom₁ hb1.symm)
            (K.comp₁ (K.eqToHom₁ hb1) (G.interTgt (G.whiskerR₂ β (G.id₁ b)) α')) := K.assoc₁ _ _ _
      _ = K.comp₁ (K.eqToHom₁ hb1.symm)
            (K.comp₁ (G.interTgt β (G.whiskerL₂ (G.id₁ b) α')) (K.eqToHom₁ ha1)) := by rw [hm]
      _ = s2TransportHom K ha1 hb1 (G.interTgt β (G.whiskerL₂ (G.id₁ b) α')) :=
          (s2TransportHom_eq_comp K ha1 hb1 _).symm
  have hStep1 : G.inter (G.whiskerR₂ β (G.id₁ b)) α' =
      K.vcomp (K.eqToHom₂ h1T.symm)
        (K.vcomp (s2TransportHom2 K ha1 hb1 (G.inter β (G.whiskerL₂ (G.id₁ b) α')))
          (K.eqToHom₂ h1S)) :=
    s2TransportHom2_of_eqToHom₁_fwd K ha1 hb1
      (G.inter β (G.whiskerL₂ (G.id₁ b) α'))
      (G.inter (G.whiskerR₂ β (G.id₁ b)) α')
      (G.interSrc_whiskerMid β (G.id₁ b) α')
      (G.interTgt_whiskerMid β (G.id₁ b) α')
      h1S h1T (G.inter_whiskerMid β (G.id₁ b) α')
  -- Step 2: G.inter β (G.whiskerL₂ (G.id₁ b) α') -> G.inter β α'
  have hWL := gray_whiskerL_id_s2TransportHom G α'
  have h2S : G.interSrc β (G.whiskerL₂ (G.id₁ b) α') = s2TransportHom K ha2 hb2 (G.interSrc β α') :=
    (congrArg (G.interSrc β) hWL).trans (gray_interSrc_s2TransportHom_right G (G.id_comp₁ _) (G.id_comp₁ _) β α')
  have h2T : G.interTgt β (G.whiskerL₂ (G.id₁ b) α') = s2TransportHom K ha2 hb2 (G.interTgt β α') :=
    (congrArg (G.interTgt β) hWL).trans (gray_interTgt_s2TransportHom_right G (G.id_comp₁ _) (G.id_comp₁ _) β α')
  have hStep2 : G.inter β (G.whiskerL₂ (G.id₁ b) α') =
      K.vcomp (K.eqToHom₂ h2T.symm)
        (K.vcomp (s2TransportHom2 K ha2 hb2 (G.inter β α'))
          (K.eqToHom₂ h2S)) := by
    have hRaw := gray_inter_s2TransportHom_right G (G.id_comp₁ _) (G.id_comp₁ _) β α'
    clear hStep1 h1S h1T
    revert h2S h2T
    rw [hWL]
    intro _ _
    exact hRaw
  -- Step 3: G.inter β α' -> G.whiskerR₃ (G.inter β α) (G.id₁ a)
  have hStep3 : G.inter β α' =
      K.vcomp (K.eqToHom₂ (s2TransportHom_of_eqToHom₁_symm K ha3.symm hb3.symm (G.interTgt_whiskerR β α (G.id₁ a))).symm)
        (K.vcomp (s2TransportHom2 K ha3 hb3 (G.whiskerR₃ (G.inter β α) (G.id₁ a)))
          (K.eqToHom₂ (s2TransportHom_of_eqToHom₁_symm K ha3.symm hb3.symm (G.interSrc_whiskerR β α (G.id₁ a))))) :=
    s2TransportHom2_of_eqToHom₁_symm K ha3.symm hb3.symm
      (G.inter β α') (G.whiskerR₃ (G.inter β α) (G.id₁ a))
      (G.interSrc_whiskerR β α (G.id₁ a)) (G.interTgt_whiskerR β α (G.id₁ a))
      (G.inter_whiskerR β α (G.id₁ a))
  -- Combine Steps 1, 2, 3
  rw [hStep1, hStep2, hStep3]
  simp only [← s2TransportHom2_vcomp, s2TransportHom2_eqToHom₂, s2TransportHom2_trans,
    K.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_vcomp_eqToHom₂_vcomp]
  rfl

private theorem gray_interInv_id_whiskerR₃ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (hS : G.interSrc (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
            (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
        ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
            (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
        (G.whiskerR₂ (G.interSrc β α) (G.id₁ a)))
    (hT : G.interTgt (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
            (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
        ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
            (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
        (G.whiskerR₂ (G.interTgt β α) (G.id₁ a))) :
    G.interInv (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hS.symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c)
            ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
                (G.assoc₁ g₁ f₁ (G.id₁ a)).symm))
            ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
              ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
                (G.assoc₁ g₂ f₂ (G.id₁ a)).symm))
            (G.whiskerR₃ (G.interInv β α) (G.id₁ a)))
          ((G.hom a c).eqToHom₂ hT)) :=
  s2_conj_transport_inv (G.hom a c) _ _ hS hT
    (G.inter (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)))
    (G.interInv (G.whiskerR₂ β (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)))
    (G.whiskerR₃ (G.inter β α) (G.id₁ a))
    (G.whiskerR₃ (G.interInv β α) (G.id₁ a))
    (gray_inter_id_whiskerR₃ G β α hS hT)
    (G.inter_comp_inv _ _)
    ((G.whiskerR₃_vcomp (G.interInv β α) (G.inter β α) (G.id₁ a)).symm.trans
      ((congrArg (fun m => G.whiskerR₃ m (G.id₁ a)) (G.inter_inv_comp β α)).trans
        (G.whiskerR₃_id _ (G.id₁ a))))

private theorem pullbackGray_interInv_eq (G : GrayCategory) (D : GrayPullbackData G) {a b c : G.Obj}
    {q₁ q₂ : D.Hom₁ b c} {p₁ p₂ : D.Hom₁ a b}
    (β : (pullbackGray G D).Hom₂ q₁ q₂) (α : (pullbackGray G D).Hom₂ p₁ p₂) :
    let K := G.hom a c
    @Eq (K.Hom2
          (K.comp₁ (s2TransportHom K (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂) (G.whiskerL₂ (D.eval q₂) α))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (G.whiskerR₂ β (D.eval p₁))))
          (K.comp₁ (s2TransportHom K (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂) (G.whiskerR₂ β (D.eval p₂)))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (G.whiskerL₂ (D.eval q₁) α))))
      ((pullbackGray G D).interInv β α)
      (K.vcomp (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂)
          (G.whiskerR₂ β (D.eval p₂)) (G.whiskerL₂ (D.eval q₁) α)).symm)
        (K.vcomp (s2TransportHom2 K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interInv β α))
          (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂)
            (G.whiskerL₂ (D.eval q₂) α) (G.whiskerR₂ β (D.eval p₁)))))) := by
  intro K
  dsimp only [pullbackGray]
  generalize h00 : D.eval_comp q₁ p₁ = e00
  generalize h01 : D.eval_comp q₁ p₂ = e01
  generalize h10 : D.eval_comp q₂ p₁ = e10
  generalize h11 : D.eval_comp q₂ p₂ = e11
  clear h00 h01 h10 h11
  generalize D.eval (D.comp₁ q₁ p₁) = gf at e00 ⊢
  generalize D.eval (D.comp₁ q₁ p₂) = gf' at e01 ⊢
  generalize D.eval (D.comp₁ q₂ p₁) = g'f at e10 ⊢
  generalize D.eval (D.comp₁ q₂ p₂) = g'f' at e11 ⊢
  subst e00; subst e01; subst e10; subst e11
  change G.interInv β α = K.vcomp (K.id₂ _) (K.vcomp (G.interInv β α) (K.id₂ _))
  rw [K.id_vcomp, K.vcomp_id]

/-! ### Part 4 Layer 3: `yonedaCompNat_comp` -/

private theorem stBinCompTo_val (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g f)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      (stBinCompTo T g f).1
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (binCompRaw T g f) (Diag1Cell.id (gpsDiagData T) a))) := rfl

private theorem stToFun_compHom_conj (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ f₃ : T.Hom₁ a b} (β : T.Hom₂ f₂ f₃) (α : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a b
    let id_a : G.Hom₁ a a := G.id₁ a
    (stToFun T a b).mapCompHom β α =
      D.vcomp (D.eqToHom₂ rfl)
        (D.vcomp (s2TransportHom2 D rfl rfl (G.whiskerR₃ (y₂_vcomp_hom T β α) id_a))
          (D.eqToHom₂ (G.whiskerR₂_comp (y₂ T β) (y₂ T α) id_a).symm)) :=
  (D_id_vcomp_aux ((diagramGray (gpsDiagData T)).hom a b) _).symm
  where
    D_id_vcomp_aux (D : Strict2Cat) {x y : D.Obj} {u v : D.Hom x y} (Φ : D.Hom2 u v) :
        D.vcomp (D.eqToHom₂ rfl) Φ = Φ := D.id_vcomp Φ

private theorem st_whiskerR₂_comp_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₃).comp ((y₁ T f).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerR₂ (((st T).hom b c).comp₁ (y₂_st T β₂) (y₂_st T β₁)) (.cons f .nil)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerR (((diagramGray (gpsDiagData T)).hom b c).comp₁ (y₂ T β₂) (y₂ T β₁)) (y₁ T f))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerR₂_val T (((st T).hom b c).comp₁ (y₂_st T β₂) (y₂_st T β₁)) (.cons f .nil)).trans ?_
  have h1 : G.whiskerR₂ (((st T).hom b c).comp₁ (y₂_st T β₂) (y₂_st T β₁)).1 (eval1G T (.cons f .nil)) =
      s2TransportHom D
        ((G.assoc₁ (G.comp₁ (y₁ T g₁) (G.id₁ b)) (y₁ T f) (G.id₁ a)).symm.trans
          (congrArg (fun x => G.comp₁ x (G.id₁ a))
            ((G.assoc₁ (y₁ T g₁) (G.id₁ b) (y₁ T f)).trans (congrArg (G.comp₁ (y₁ T g₁)) (G.id_comp₁ (y₁ T f))))))
        ((G.assoc₁ (G.comp₁ (y₁ T g₃) (G.id₁ b)) (y₁ T f) (G.id₁ a)).symm.trans
          (congrArg (fun x => G.comp₁ x (G.id₁ a))
            ((G.assoc₁ (y₁ T g₃) (G.id₁ b) (y₁ T f)).trans (congrArg (G.comp₁ (y₁ T g₃)) (G.id_comp₁ (y₁ T f))))))
        (G.whiskerR₂ (G.whiskerR₂ ((G.hom b c).comp₁ (y₂ T β₂) (y₂ T β₁)) (y₁ T f)) (G.id₁ a)) :=
    (congrArg (fun m => G.whiskerR₂ m (eval1G T (.cons f .nil)))
      (G.whiskerR₂_comp (y₂ T β₂) (y₂ T β₁) (G.id₁ b)).symm).trans
    (gray_whiskerR₂_id_whiskerR₂ G ((G.hom b c).comp₁ (y₂ T β₂) (y₂ T β₁)) (y₁ T f))
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g₁ .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g₃ .nil) (.cons f .nil))) h1).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g₁ .nil) (.cons f .nil))
      (eval1G_comp_eq T (.cons g₃ .nil) (.cons f .nil)) _)

private theorem st_whiskerL₂_comp_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ f₃ : T.Hom₁ a b} (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).comp₁ (y₂_st T α₂) (y₂_st T α₁))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T g) (((diagramGray (gpsDiagData T)).hom a b).comp₁ (y₂ T α₂) (y₂ T α₁)))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  refine (st_whiskerL₂_val T (.cons g .nil) (((st T).hom a b).comp₁ (y₂_st T α₂) (y₂_st T α₁))).trans ?_
  have h1 : G.whiskerL₂ (eval1G T (.cons g .nil)) (((st T).hom a b).comp₁ (y₂_st T α₂) (y₂_st T α₁)).1 =
      s2TransportHom D
        ((G.assoc₁ (y₁ T g) (G.id₁ b) (G.comp₁ (y₁ T f₁) (G.id₁ a))).trans
          ((congrArg (G.comp₁ (y₁ T g)) (G.id_comp₁ (G.comp₁ (y₁ T f₁) (G.id₁ a)))).trans
            (G.assoc₁ (y₁ T g) (y₁ T f₁) (G.id₁ a)).symm))
        ((G.assoc₁ (y₁ T g) (G.id₁ b) (G.comp₁ (y₁ T f₃) (G.id₁ a))).trans
          ((congrArg (G.comp₁ (y₁ T g)) (G.id_comp₁ (G.comp₁ (y₁ T f₃) (G.id₁ a)))).trans
            (G.assoc₁ (y₁ T g) (y₁ T f₃) (G.id₁ a)).symm))
        (G.whiskerR₂ (G.whiskerL₂ (y₁ T g) ((G.hom a b).comp₁ (y₂ T α₂) (y₂ T α₁))) (G.id₁ a)) :=
    (congrArg (fun m => G.whiskerL₂ (eval1G T (.cons g .nil)) m)
      (G.whiskerR₂_comp (y₂ T α₂) (y₂ T α₁) (G.id₁ a)).symm).trans
    (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g) ((G.hom a b).comp₁ (y₂ T α₂) (y₂ T α₁)))
  exact (congrArg (s2TransportHom D (eval1G_comp_eq T (.cons g .nil) (.cons f₁ .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f₃ .nil))) h1).trans
    (s2TransportHom_trans D _ _ (eval1G_comp_eq T (.cons g .nil) (.cons f₁ .nil))
      (eval1G_comp_eq T (.cons g .nil) (.cons f₃ .nil)) _)

private theorem st_whiskerR₃_compHom (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    (st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f .nil) =
      D.vcomp (D.eqToHom₂ (st_whiskerR₂_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) f).symm)
        (D.vcomp
          (s2TransportHom2 D
            (G.assoc₁ (y₁ T g₁) (y₁ T f) id_a).symm (G.assoc₁ (y₁ T g₃) (y₁ T f) id_a).symm
            (G.whiskerR₃ (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f)) id_a))
          (D.eqToHom₂ (st_whiskerR₂_comp_y₂_eq T β₂ β₁ f))) :=
  st_whiskerR₃_of_conj T ((stToFun T b c).mapCompHom β₂ β₁) (.cons f .nil) _ _
    (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)).symm
    _ (gray_whiskerR₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₂ T ((T.hom b c).comp₁ β₂ β₁)) (y₁ T f))
    (st_whiskerR₂_comp_y₂_eq T β₂ β₁ f) (st_whiskerR₂_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) f) _
    (gray_whiskerR₃_vcomp_eqToHom₂_id_whiskerR₃ (diagramGray (gpsDiagData T))
      (y₂_vcomp_hom T β₂ β₁) (Diag2Cell.whiskerR_vcomp (y₂ T β₂) (y₂ T β₁) (Diag1Cell.id (gpsDiagData T) b)).symm (y₁ T f))

private theorem st_whiskerL₃_compHom (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ f₃ : T.Hom₁ a b} (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    (st T).whiskerL₃ (.cons g .nil) ((stToFun T a b).mapCompHom α₂ α₁) =
      D.vcomp (D.eqToHom₂ (st_whiskerL₂_y₂_eq T g ((T.hom a b).comp₁ α₂ α₁)).symm)
        (D.vcomp
          (s2TransportHom2 D
            (G.assoc₁ (y₁ T g) (y₁ T f₁) id_a).symm (G.assoc₁ (y₁ T g) (y₁ T f₃) id_a).symm
            (G.whiskerR₃ (G.whiskerL₃ (y₁ T g) (y₂_vcomp_hom T α₂ α₁)) id_a))
          (D.eqToHom₂ (st_whiskerL₂_comp_y₂_eq T g α₂ α₁))) :=
  st_whiskerL₃_of_conj T (.cons g .nil) ((stToFun T a b).mapCompHom α₂ α₁) _ _
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
    _ (gray_whiskerL₂_id_whiskerR₂ (diagramGray (gpsDiagData T)) (y₁ T g) (y₂ T ((T.hom a b).comp₁ α₂ α₁)))
    (st_whiskerL₂_comp_y₂_eq T g α₂ α₁) (st_whiskerL₂_y₂_eq T g ((T.hom a b).comp₁ α₂ α₁)) _
    (gray_whiskerL₃_vcomp_eqToHom₂_id_whiskerR₃ (diagramGray (gpsDiagData T))
      (y₁ T g) (y₂_vcomp_hom T α₂ α₁) (Diag2Cell.whiskerR_vcomp (y₂ T α₂) (y₂ T α₁) (Diag1Cell.id (gpsDiagData T) a)).symm)

private theorem st_interSrc_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₂).comp ((y₁ T f₂).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).interSrc (y₂_st T β) (y₂_st T α)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR ((diagramGray (gpsDiagData T)).interSrc (y₂ T β) (y₂ T α))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  exact (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T β f₂)) (st_whiskerL₂_y₂_eq T g₁ α)).trans
    ((s2TransportHom_comp₁ D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₁) (y₁ T f₂) id_a).symm (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm _ _).trans
      (congrArg (s2TransportHom D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm)
        (G.whiskerR₂_comp (G.whiskerR₂ (y₂ T β) (y₁ T f₂)) (G.whiskerL₂ (y₁ T g₁) (y₂ T α)) id_a).symm))

private theorem st_interTgt_y₂_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₂).comp ((y₁ T f₂).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).interTgt (y₂_st T β) (y₂_st T α)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR ((diagramGray (gpsDiagData T)).interTgt (y₂ T β) (y₂ T α))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  exact (congr (congrArg D.comp₁ (st_whiskerL₂_y₂_eq T g₂ α)) (st_whiskerR₂_y₂_eq T β f₁)).trans
    ((s2TransportHom_comp₁ D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₁) id_a).symm (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm _ _).trans
      (congrArg (s2TransportHom D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm)
        (G.whiskerR₂_comp (G.whiskerL₂ (y₁ T g₂) (y₂ T α)) (G.whiskerR₂ (y₂ T β) (y₁ T f₁)) id_a).symm))

private theorem sub2Gray_pullbackGray_interInv_eq (G : GrayCategory) (D : GrayPullbackData G)
    (S : GraySub2Pred (pullbackGray G D)) {a b c : G.Obj}
    {q₁ q₂ : D.Hom₁ b c} {p₁ p₂ : D.Hom₁ a b}
    (β : (sub2Gray (pullbackGray G D) S).Hom₂ q₁ q₂)
    (α : (sub2Gray (pullbackGray G D) S).Hom₂ p₁ p₂)
    (hS : ((sub2Gray (pullbackGray G D) S).interSrc β α).1 =
      s2TransportHom (G.hom a c) (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interSrc β.1 α.1))
    (hT : ((sub2Gray (pullbackGray G D) S).interTgt β α).1 =
      s2TransportHom (G.hom a c) (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interTgt β.1 α.1)) :
    (sub2Gray (pullbackGray G D) S).interInv β α =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hS.symm)
        ((G.hom a c).vcomp
          (s2TransportHom2 (G.hom a c) (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interInv β.1 α.1))
          ((G.hom a c).eqToHom₂ hT)) :=
  pullbackGray_interInv_eq G D β.1 α.1

private theorem st_interInv_y₂_conj (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    (st T).interInv (y₂_st T β) (y₂_st T α) =
      D.vcomp (D.eqToHom₂ (st_interSrc_y₂_eq T β α).symm)
        (D.vcomp
          (s2TransportHom2 D
            (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm
            (G.whiskerR₃ (G.interInv (y₂ T β) (y₂ T α)) id_a))
          (D.eqToHom₂ (st_interTgt_y₂_eq T β α))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let h11 := (G.assoc₁ (y₁ T g₁) (G.id₁ b) (G.comp₁ (y₁ T f₁) id_a)).trans
    ((congrArg (G.comp₁ (y₁ T g₁)) (G.id_comp₁ (G.comp₁ (y₁ T f₁) id_a))).trans
      (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm)
  let h12 := (G.assoc₁ (y₁ T g₁) (G.id₁ b) (G.comp₁ (y₁ T f₂) id_a)).trans
    ((congrArg (G.comp₁ (y₁ T g₁)) (G.id_comp₁ (G.comp₁ (y₁ T f₂) id_a))).trans
      (G.assoc₁ (y₁ T g₁) (y₁ T f₂) id_a).symm)
  let h21 := (G.assoc₁ (y₁ T g₂) (G.id₁ b) (G.comp₁ (y₁ T f₁) id_a)).trans
    ((congrArg (G.comp₁ (y₁ T g₂)) (G.id_comp₁ (G.comp₁ (y₁ T f₁) id_a))).trans
      (G.assoc₁ (y₁ T g₂) (y₁ T f₁) id_a).symm)
  let h22 := (G.assoc₁ (y₁ T g₂) (G.id₁ b) (G.comp₁ (y₁ T f₂) id_a)).trans
    ((congrArg (G.comp₁ (y₁ T g₂)) (G.id_comp₁ (G.comp₁ (y₁ T f₂) id_a))).trans
      (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm)
  have hGS : G.interSrc (G.whiskerR₂ (y₂ T β) (G.id₁ b)) (G.whiskerR₂ (y₂ T α) (G.id₁ a)) =
      s2TransportHom D h11 h22 (G.whiskerR₂ (G.interSrc (y₂ T β) (y₂ T α)) id_a) :=
    (congr (congrArg D.comp₁ (gray_whiskerR₂_id_whiskerR₂ G (y₂ T β) (y₁ T f₂)))
      (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g₁) (y₂ T α))).trans
    ((s2TransportHom_comp₁ D h11 h12 h22
        (G.whiskerR₂ (G.whiskerR₂ (y₂ T β) (y₁ T f₂)) id_a)
        (G.whiskerR₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α)) id_a)).trans
      (congrArg (s2TransportHom D h11 h22)
        (G.whiskerR₂_comp (G.whiskerR₂ (y₂ T β) (y₁ T f₂)) (G.whiskerL₂ (y₁ T g₁) (y₂ T α)) id_a).symm))
  have hGT : G.interTgt (G.whiskerR₂ (y₂ T β) (G.id₁ b)) (G.whiskerR₂ (y₂ T α) (G.id₁ a)) =
      s2TransportHom D h11 h22 (G.whiskerR₂ (G.interTgt (y₂ T β) (y₂ T α)) id_a) :=
    (congr (congrArg D.comp₁ (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g₂) (y₂ T α)))
      (gray_whiskerR₂_id_whiskerR₂ G (y₂ T β) (y₁ T f₁))).trans
    ((s2TransportHom_comp₁ D h11 h21 h22
        (G.whiskerR₂ (G.whiskerL₂ (y₁ T g₂) (y₂ T α)) id_a)
        (G.whiskerR₂ (G.whiskerR₂ (y₂ T β) (y₁ T f₁)) id_a)).trans
      (congrArg (s2TransportHom D h11 h22)
        (G.whiskerR₂_comp (G.whiskerL₂ (y₁ T g₂) (y₂ T α)) (G.whiskerR₂ (y₂ T β) (y₁ T f₁)) id_a).symm))
  have hG := gray_interInv_id_whiskerR₃ G (y₂ T β) (y₂ T α) hGS hGT
  let he1 := eval1G_comp_eq T (.cons g₁ .nil) (.cons f₁ .nil)
  let he12 := eval1G_comp_eq T (.cons g₁ .nil) (.cons f₂ .nil)
  let he21 := eval1G_comp_eq T (.cons g₂ .nil) (.cons f₁ .nil)
  let he2 := eval1G_comp_eq T (.cons g₂ .nil) (.cons f₂ .nil)
  let hA1 := (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
  let hA2 := (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm
  have hS : ((st T).interSrc (y₂_st T β) (y₂_st T α)).1 =
      s2TransportHom D he1 he2 (G.interSrc (y₂_st T β).1 (y₂_st T α).1) :=
    (st_comp₁_val T ((st T).whiskerR₂ (y₂_st T β) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α))).trans
    ((congr (congrArg D.comp₁ (st_whiskerR₂_val T (y₂_st T β) (.cons f₂ .nil)))
      (st_whiskerL₂_val T (.cons g₁ .nil) (y₂_st T α))).trans
      (s2TransportHom_comp₁ D he1 he12 he2
        (G.whiskerR₂ (y₂_st T β).1 (eval1G T (.cons f₂ .nil)))
        (G.whiskerL₂ (eval1G T (.cons g₁ .nil)) (y₂_st T α).1)))
  have hT : ((st T).interTgt (y₂_st T β) (y₂_st T α)).1 =
      s2TransportHom D he1 he2 (G.interTgt (y₂_st T β).1 (y₂_st T α).1) :=
    (st_comp₁_val T ((st T).whiskerL₂ (.cons g₂ .nil) (y₂_st T α))
      ((st T).whiskerR₂ (y₂_st T β) (.cons f₁ .nil))).trans
    ((congr (congrArg D.comp₁ (st_whiskerL₂_val T (.cons g₂ .nil) (y₂_st T α)))
      (st_whiskerR₂_val T (y₂_st T β) (.cons f₁ .nil))).trans
      (s2TransportHom_comp₁ D he1 he21 he2
        (G.whiskerL₂ (eval1G T (.cons g₂ .nil)) (y₂_st T α).1)
        (G.whiskerR₂ (y₂_st T β).1 (eval1G T (.cons f₁ .nil)))))
  have hTr := (congrArg (s2TransportHom2 D he1 he2) hG).trans
    (s2TransportHom2_conj D he1 h11 he2 h22 hA1 hA2 hGT hGS
      ((congrArg (s2TransportHom D he1 he2) hGT).trans (s2TransportHom_trans D h11 h22 he1 he2 (G.whiskerR₂ (G.interTgt (y₂ T β) (y₂ T α)) id_a)))
      ((congrArg (s2TransportHom D he1 he2) hGS).trans (s2TransportHom_trans D h11 h22 he1 he2 (G.whiskerR₂ (G.interSrc (y₂ T β) (y₂ T α)) id_a)))
      (G.whiskerR₃ (G.interInv (y₂ T β) (y₂ T α)) id_a))
  have hVal : (st T).interInv (y₂_st T β) (y₂_st T α) =
      D.vcomp (D.eqToHom₂ hS.symm)
        (D.vcomp (s2TransportHom2 D he1 he2 (G.interInv (G.whiskerR₂ (y₂ T β) (G.id₁ b)) (G.whiskerR₂ (y₂ T α) (G.id₁ a))))
          (D.eqToHom₂ hT)) :=
    sub2Gray_pullbackGray_interInv_eq (diagramGray (gpsDiagData T)) (gpsPullbackData T)
      ((gpsNat2CellPred T).and (gpsNatCompPred T)) (y₂_st T β) (y₂_st T α) hS hT
  have hSand : ∀ {x y : D.Obj} {u u' v v' w w' : D.Hom x y}
      (p1 : v' = w) (p2 : v = v') (m : D.Hom2 u' v) (q1 : u = u') (q2 : w' = u)
      (p : v = w) (q : w' = u'),
      D.vcomp (D.eqToHom₂ p1)
        (D.vcomp (D.vcomp (D.eqToHom₂ p2) (D.vcomp m (D.eqToHom₂ q1))) (D.eqToHom₂ q2)) =
      D.vcomp (D.eqToHom₂ p) (D.vcomp m (D.eqToHom₂ q)) := by
    intro _ _ _ _ _ _ _ _ p1 p2 m q1 q2 p q; cases p1; cases p2; cases q1; cases q2
    change D.vcomp (D.id₂ _) (D.vcomp (D.vcomp (D.id₂ _) (D.vcomp m (D.id₂ _))) (D.id₂ _)) =
      D.vcomp (D.id₂ _) (D.vcomp m (D.id₂ _))
    simp only [D.id_vcomp, D.vcomp_id]
  exact hVal.trans
    ((congrArg (fun m => D.vcomp (D.eqToHom₂ hS.symm) (D.vcomp m (D.eqToHom₂ hT))) hTr).trans
      (hSand hS.symm _ _ _ hT (st_interSrc_y₂_eq T β α).symm (st_interTgt_y₂_eq T β α)))

private theorem st_compMap_src_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₂) (y₂_st T α₂))
        ((st T).interSrc (y₂_st T β₁) (y₂_st T α₁))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            ((diagramGray (gpsDiagData T)).interSrc (y₂ T β₂) (y₂ T α₂))
            ((diagramGray (gpsDiagData T)).interSrc (y₂ T β₁) (y₂ T α₁)))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  exact (congr (congrArg D.comp₁ (st_interSrc_y₂_eq T β₂ α₂)) (st_interSrc_y₂_eq T β₁ α₁)).trans
    ((s2TransportHom_comp₁ D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm _ _).trans
      (congrArg (s2TransportHom D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem st_compMap_mid1_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil))
        (((st T).hom a c).comp₁ ((st T).interTgt (y₂_st T β₁) (y₂_st T α₂))
          ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            ((diagramGray (gpsDiagData T)).whiskerR₂ (y₂ T β₂) (y₁ T f₃))
            (((diagramGray (gpsDiagData T)).hom a c).comp₁
              ((diagramGray (gpsDiagData T)).interTgt (y₂ T β₁) (y₂ T α₂))
              ((diagramGray (gpsDiagData T)).whiskerL₂ (y₁ T g₁) (y₂ T α₁))))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  have hInner :
      (((st T).hom a c).comp₁ ((st T).interTgt (y₂_st T β₁) (y₂_st T α₂))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))).1 =
      s2TransportHom D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₃) id_a).symm
        (G.whiskerR₂ (D.comp₁ (G.interTgt (y₂ T β₁) (y₂ T α₂))
          (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a) :=
    (congr (congrArg D.comp₁ (st_interTgt_y₂_eq T β₁ α₂)) (st_whiskerL₂_y₂_eq T g₁ α₁)).trans
      ((s2TransportHom_comp₁ D _ _ _ _ _).trans
        (congrArg (s2TransportHom D _ _) (G.whiskerR₂_comp _ _ id_a).symm))
  exact (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T β₂ f₃)) hInner).trans
    ((s2TransportHom_comp₁ D _ _ _ _ _).trans
      (congrArg (s2TransportHom D _ _) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem st_compMap_mid2_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil))
        (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₁) (y₂_st T α₂))
          ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            ((diagramGray (gpsDiagData T)).whiskerR₂ (y₂ T β₂) (y₁ T f₃))
            (((diagramGray (gpsDiagData T)).hom a c).comp₁
              ((diagramGray (gpsDiagData T)).interSrc (y₂ T β₁) (y₂ T α₂))
              ((diagramGray (gpsDiagData T)).whiskerL₂ (y₁ T g₁) (y₂ T α₁))))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  have hInner :
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₁) (y₂_st T α₂))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))).1 =
      s2TransportHom D (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
        (G.assoc₁ (y₁ T g₂) (y₁ T f₃) id_a).symm
        (G.whiskerR₂ (D.comp₁ (G.interSrc (y₂ T β₁) (y₂ T α₂))
          (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a) :=
    (congr (congrArg D.comp₁ (st_interSrc_y₂_eq T β₁ α₂)) (st_whiskerL₂_y₂_eq T g₁ α₁)).trans
      ((s2TransportHom_comp₁ D _ _ _ _ _).trans
        (congrArg (s2TransportHom D _ _) (G.whiskerR₂_comp _ _ id_a).symm))
  exact (congr (congrArg D.comp₁ (st_whiskerR₂_y₂_eq T β₂ f₃)) hInner).trans
    ((s2TransportHom_comp₁ D _ _ _ _ _).trans
      (congrArg (s2TransportHom D _ _) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem st_compMap_tgt_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T g₁).comp ((y₁ T f₁).comp (Diag1Cell.id (gpsDiagData T) a)))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      (((st T).interSrc (((st T).hom b c).comp₁ (y₂_st T β₂) (y₂_st T β₁))
        (((st T).hom a b).comp₁ (y₂_st T α₂) (y₂_st T α₁))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          ((diagramGray (gpsDiagData T)).interSrc
            (((diagramGray (gpsDiagData T)).hom b c).comp₁ (y₂ T β₂) (y₂ T β₁))
            (((diagramGray (gpsDiagData T)).hom a b).comp₁ (y₂ T α₂) (y₂ T α₁)))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  exact (congr (congrArg D.comp₁ (st_whiskerR₂_comp_y₂_eq T β₂ β₁ f₃))
      (st_whiskerL₂_comp_y₂_eq T g₁ α₂ α₁)).trans
    ((s2TransportHom_comp₁ D _ _ _ _ _).trans
      (congrArg (s2TransportHom D _ _) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem st_compMapCompHom_conj (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁) =
      D.vcomp (D.eqToHom₂ (st_compMap_tgt_eq T β₂ β₁ α₂ α₁).symm)
        (D.vcomp
          (s2TransportHom2 D
            (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
            (G.whiskerR₃ (GrayCategory.compMapCompHom G (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)) id_a))
          (D.eqToHom₂ (st_compMap_src_eq T β₂ β₁ α₂ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let h11 := (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
  let h12 := (G.assoc₁ (y₁ T g₁) (y₁ T f₂) id_a).symm
  let h23 := (G.assoc₁ (y₁ T g₂) (y₁ T f₃) id_a).symm
  let h33 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  have hIdR :
      ((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil)) =
        D.vcomp (D.eqToHom₂ (st_whiskerR₂_y₂_eq T β₂ f₃).symm)
          (D.vcomp (s2TransportHom2 D h23 h33
              (G.whiskerR₃ (D.id₂ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃))) id_a))
            (D.eqToHom₂ (st_whiskerR₂_y₂_eq T β₂ f₃))) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D h23 h33 (st_whiskerR₂_y₂_eq T β₂ f₃)).symm.trans
      (s2_conj_transport_eq D h23 h33 (st_whiskerR₂_y₂_eq T β₂ f₃) (st_whiskerR₂_y₂_eq T β₂ f₃)
        (G.whiskerR₃_id _ id_a).symm))
  have hIdL :
      ((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)) =
        D.vcomp (D.eqToHom₂ (st_whiskerL₂_y₂_eq T g₁ α₁).symm)
          (D.vcomp (s2TransportHom2 D h11 h12
              (G.whiskerR₃ (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a))
            (D.eqToHom₂ (st_whiskerL₂_y₂_eq T g₁ α₁))) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D h11 h12 (st_whiskerL₂_y₂_eq T g₁ α₁)).symm.trans
      (s2_conj_transport_eq D h11 h12 (st_whiskerL₂_y₂_eq T g₁ α₁) (st_whiskerL₂_y₂_eq T g₁ α₁)
        (G.whiskerR₃_id _ id_a).symm))
  have hMid1Inner :
      (((st T).hom a c).comp₁ ((st T).interTgt (y₂_st T β₁) (y₂_st T α₂))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))).1 =
      s2TransportHom D h11 h23
        (G.whiskerR₂ (D.comp₁ (G.interTgt (y₂ T β₁) (y₂ T α₂))
          (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a) :=
    (congr (congrArg D.comp₁ (st_interTgt_y₂_eq T β₁ α₂)) (st_whiskerL₂_y₂_eq T g₁ α₁)).trans
      ((s2TransportHom_comp₁ D h11 h12 h23 _ _).trans
        (congrArg (s2TransportHom D h11 h23) (G.whiskerR₂_comp _ _ id_a).symm))
  have hMid2Inner :
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₁) (y₂_st T α₂))
        ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))).1 =
      s2TransportHom D h11 h23
        (G.whiskerR₂ (D.comp₁ (G.interSrc (y₂ T β₁) (y₂ T α₂))
          (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))) id_a) :=
    (congr (congrArg D.comp₁ (st_interSrc_y₂_eq T β₁ α₂)) (st_whiskerL₂_y₂_eq T g₁ α₁)).trans
      ((s2TransportHom_comp₁ D h11 h12 h23 _ _).trans
        (congrArg (s2TransportHom D h11 h23) (G.whiskerR₂_comp _ _ id_a).symm))
  have hInnerH := st_hcomp_conj_whiskerR T
    ((st T).interInv (y₂_st T β₁) (y₂_st T α₂))
    (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)))
    id_a h11 h12 h23
    (st_interTgt_y₂_eq T β₁ α₂) (st_interSrc_y₂_eq T β₁ α₂)
    (st_whiskerL₂_y₂_eq T g₁ α₁) (st_whiskerL₂_y₂_eq T g₁ α₁)
    (G.interInv (y₂ T β₁) (y₂ T α₂))
    (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁)))
    (st_interInv_y₂_conj T β₁ α₂) hIdL hMid1Inner hMid2Inner
  have hMidH := st_hcomp_conj_whiskerR T
    (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil)))
    (((st T).hom a c).hcomp ((st T).interInv (y₂_st T β₁) (y₂_st T α₂))
      (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁))))
    id_a h11 h23 h33
    (st_whiskerR₂_y₂_eq T β₂ f₃) (st_whiskerR₂_y₂_eq T β₂ f₃)
    hMid1Inner hMid2Inner
    (D.id₂ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃)))
    (D.hcomp (G.interInv (y₂ T β₁) (y₂ T α₂)) (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))))
    hIdR hInnerH (st_compMap_mid1_eq T β₂ β₁ α₂ α₁) (st_compMap_mid2_eq T β₂ β₁ α₂ α₁)
  have hEqSrc :
      ((st T).hom a c).eqToHom₂ ((st T).compMap_src_eq (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁)) =
        D.vcomp (D.eqToHom₂ (st_compMap_mid1_eq T β₂ β₁ α₂ α₁).symm)
          (D.vcomp (s2TransportHom2 D h11 h33
              (G.whiskerR₃ (D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) id_a))
            (D.eqToHom₂ (st_compMap_src_eq T β₂ β₁ α₂ α₁))) :=
    (st_eqToHom₂_eq T _).trans
      ((s2_conj_transport_eqToHom₂ D h11 h33 (st_compMap_src_eq T β₂ β₁ α₂ α₁)
          (st_compMap_mid1_eq T β₂ β₁ α₂ α₁) _
          (congrArg (fun m => G.whiskerR₂ m id_a) (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)))).trans
        (s2_conj_transport_eq D h11 h33 (st_compMap_src_eq T β₂ β₁ α₂ α₁) (st_compMap_mid1_eq T β₂ β₁ α₂ α₁)
          (gray_whiskerR₃_eqToHom₂ G _ id_a).symm))
  have hEqTgt :
      ((st T).hom a c).eqToHom₂ ((st T).compMap_tgt_eq (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁)) =
        D.vcomp (D.eqToHom₂ (st_compMap_tgt_eq T β₂ β₁ α₂ α₁).symm)
          (D.vcomp (s2TransportHom2 D h11 h33
              (G.whiskerR₃ (D.eqToHom₂ (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) id_a))
            (D.eqToHom₂ (st_compMap_mid2_eq T β₂ β₁ α₂ α₁))) :=
    (st_eqToHom₂_eq T _).trans
      ((s2_conj_transport_eqToHom₂ D h11 h33 (st_compMap_mid2_eq T β₂ β₁ α₂ α₁)
          (st_compMap_tgt_eq T β₂ β₁ α₂ α₁) _
          (congrArg (fun m => G.whiskerR₂ m id_a) (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)))).trans
        (s2_conj_transport_eq D h11 h33 (st_compMap_mid2_eq T β₂ β₁ α₂ α₁) (st_compMap_tgt_eq T β₂ β₁ α₂ α₁)
          (gray_whiskerR₃_eqToHom₂ G _ id_a).symm))
  have hV1 := (st_vcomp_conj T
    (((st T).hom a c).hcomp
      (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil)))
      (((st T).hom a c).hcomp ((st T).interInv (y₂_st T β₁) (y₂_st T α₂))
        (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)))))
    (((st T).hom a c).eqToHom₂ ((st T).compMap_src_eq (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁)))
    h11 h33
    (st_compMap_src_eq T β₂ β₁ α₂ α₁) (st_compMap_mid1_eq T β₂ β₁ α₂ α₁)
    (st_compMap_mid2_eq T β₂ β₁ α₂ α₁)
    (G.whiskerR₃ (D.hcomp (D.id₂ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃)))
      (D.hcomp (G.interInv (y₂ T β₁) (y₂ T α₂)) (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁))))) id_a)
    (G.whiskerR₃ (D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) id_a)
    hMidH hEqSrc).trans
    (s2_conj_transport_eq D h11 h33 (st_compMap_src_eq T β₂ β₁ α₂ α₁) (st_compMap_mid2_eq T β₂ β₁ α₂ α₁)
      (G.whiskerR₃_vcomp _ _ id_a).symm)
  exact (st_vcomp_conj T
    (((st T).hom a c).eqToHom₂ ((st T).compMap_tgt_eq (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁)))
    (((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β₂) (.cons f₃ .nil)))
        (((st T).hom a c).hcomp ((st T).interInv (y₂_st T β₁) (y₂_st T α₂))
          (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α₁)))))
      (((st T).hom a c).eqToHom₂ ((st T).compMap_src_eq (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))))
    h11 h33
    (st_compMap_src_eq T β₂ β₁ α₂ α₁) (st_compMap_mid2_eq T β₂ β₁ α₂ α₁)
    (st_compMap_tgt_eq T β₂ β₁ α₂ α₁)
    (G.whiskerR₃ (D.eqToHom₂ (G.compMap_tgt_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))) id_a)
    (G.whiskerR₃ (D.vcomp (D.hcomp (D.id₂ (G.whiskerR₂ (y₂ T β₂) (y₁ T f₃)))
      (D.hcomp (G.interInv (y₂ T β₁) (y₂ T α₂)) (D.id₂ (G.whiskerL₂ (y₁ T g₁) (y₂ T α₁)))))
      (D.eqToHom₂ (G.compMap_src_eq (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)))) id_a)
    hEqTgt hV1).trans
    (s2_conj_transport_eq D h11 h33 (st_compMap_src_eq T β₂ β₁ α₂ α₁) (st_compMap_tgt_eq T β₂ β₁ α₂ α₁)
      (G.whiskerR₃_vcomp _ _ id_a).symm)

private theorem st_gMapComp_conj (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let gMapComp := ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
        ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁)))
      (GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))
    let gMapCompRaw := D.vcomp
      (D.hcomp (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
        (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)))
      (GrayCategory.compMapCompHom G (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))
    gMapComp =
      D.vcomp (D.eqToHom₂ (st_interSrc_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)).symm)
        (D.vcomp
          (s2TransportHom2 D
            (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
            (G.whiskerR₃ gMapCompRaw id_a))
          (D.eqToHom₂ (st_compMap_src_eq T β₂ β₁ α₂ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let h11 := (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
  let h13 := (G.assoc₁ (y₁ T g₁) (y₁ T f₃) id_a).symm
  let h33 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  have hH := st_hcomp_conj_whiskerR T
    ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
    ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁))
    id_a h11 h13 h33
    (st_whiskerR₂_comp_y₂_eq T β₂ β₁ f₃)
    (st_whiskerR₂_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) f₃)
    (st_whiskerL₂_comp_y₂_eq T g₁ α₂ α₁)
    (st_whiskerL₂_y₂_eq T g₁ ((T.hom a b).comp₁ α₂ α₁))
    (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
    (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁))
    (st_whiskerR₃_compHom T β₂ β₁ f₃)
    (st_whiskerL₃_compHom T g₁ α₂ α₁)
    (st_compMap_tgt_eq T β₂ β₁ α₂ α₁)
    (st_interSrc_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
  exact (st_vcomp_conj T
    (((st T).hom a c).hcomp
      ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
      ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁)))
    (GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))
    h11 h33
    (st_compMap_src_eq T β₂ β₁ α₂ α₁)
    (st_compMap_tgt_eq T β₂ β₁ α₂ α₁)
    (st_interSrc_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
    (G.whiskerR₃ (D.hcomp (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
      (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁))) id_a)
    (G.whiskerR₃ (GrayCategory.compMapCompHom G (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁)) id_a)
    hH (st_compMapCompHom_conj T β₂ β₁ α₂ α₁)).trans
    (s2_conj_transport_eq D h11 h33 (st_compMap_src_eq T β₂ β₁ α₂ α₁)
      (st_interSrc_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (G.whiskerR₃_vcomp _ _ id_a).symm)

private theorem yonedaComp_comp_src_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g₁ f₁)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ (stBinCompTo T g₃ f₃)
        (((st T).hom a c).comp₁ (y₂_st T (T.comp₂ β₂ α₂)) (y₂_st T (T.comp₂ β₁ α₁)))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁ (binCompRaw T g₃ f₃)
            (((diagramGray (gpsDiagData T)).hom a c).comp₁ (y₂ T (T.comp₂ β₂ α₂)) (y₂ T (T.comp₂ β₁ α₁))))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  exact (congr (congrArg D.comp₁ (stBinCompTo_val T g₃ f₃))
      (G.whiskerR₂_comp (y₂ T (T.comp₂ β₂ α₂)) (y₂ T (T.comp₂ β₁ α₁)) id_a).symm).trans
    ((s2TransportHom_comp₁ D rfl rfl hA3
        (G.whiskerR₂ (binCompRaw T g₃ f₃) id_a)
        (G.whiskerR₂ (D.comp₁ (y₂ T (T.comp₂ β₂ α₂)) (y₂ T (T.comp₂ β₁ α₁))) id_a)).trans
      (congrArg (s2TransportHom D rfl hA3) (G.whiskerR₂_comp _ _ id_a).symm))

private theorem yonedaComp_comp_bot_tgt_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g₁ f₁)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g₃).comp ((y₁ T f₃).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₂) (y₂_st T α₂))
          ((st T).interSrc (y₂_st T β₁) (y₂_st T α₁)))
        (stBinCompTo T g₁ f₁)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T g₃) (y₁ T f₃) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          (((diagramGray (gpsDiagData T)).hom a c).comp₁
            (((diagramGray (gpsDiagData T)).hom a c).comp₁
              ((diagramGray (gpsDiagData T)).interSrc (y₂ T β₂) (y₂ T α₂))
              ((diagramGray (gpsDiagData T)).interSrc (y₂ T β₁) (y₂ T α₁)))
            (binCompRaw T g₁ f₁))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA1 := (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  refine (st_comp₁_val T
    (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β₂) (y₂_st T α₂))
      ((st T).interSrc (y₂_st T β₁) (y₂_st T α₁)))
    (stBinCompTo T g₁ f₁)).trans ?_
  exact (congr (congrArg D.comp₁ (st_compMap_src_eq T β₂ β₁ α₂ α₁)) (stBinCompTo_val T g₁ f₁)).trans
    ((s2TransportHom_comp₁ D rfl hA1 hA3
        (G.whiskerR₂ (D.comp₁ (G.interSrc (y₂ T β₂) (y₂ T α₂)) (G.interSrc (y₂ T β₁) (y₂ T α₁))) id_a)
        (G.whiskerR₂ (binCompRaw T g₁ f₁) id_a)).trans
      (congrArg (s2TransportHom D rfl hA3)
        (G.whiskerR₂_comp
          (D.comp₁ (G.interSrc (y₂ T β₂) (y₂ T α₂)) (G.interSrc (y₂ T β₁) (y₂ T α₁)))
          (binCompRaw T g₁ f₁) id_a).symm))

set_option maxHeartbeats 400000 in
private theorem yonedaCompNat_comp_lhs (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
    let fMapComp : ((st T).hom a c).Hom2
        (((st T).hom a c).comp₁ (y₂_st T (T.comp₂ β₂ α₂)) (y₂_st T (T.comp₂ β₁ α₁)))
        (y₂_st T (T.comp₂ ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))) :=
      ((st T).hom a c).vcomp
        (y₃_path T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
        ((stToFun T a c).mapCompHom (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
    let fMapCompRaw := D.vcomp
      (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
      (y₂_vcomp_hom T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
    ((st T).hom a c).vcomp
      (yonedaCompNatHom T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g₃ f₃)) fMapComp) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)).symm)
      (D.vcomp
        (s2TransportHom2 D rfl hA3
          (G.whiskerR₃
            (D.vcomp (yonedaCompNatRaw T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
              (D.hcomp (D.id₂ (binCompRaw T g₃ f₃)) fMapCompRaw))
            id_a))
        (D.eqToHom₂ (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  have hBin3 := stBinCompTo_val T g₃ f₃
  have hIdBin3 :
      ((st T).hom a c).id₂ (stBinCompTo T g₃ f₃) =
        D.vcomp (D.eqToHom₂ hBin3.symm)
          (D.vcomp (s2TransportHom2 D rfl hA3 (G.whiskerR₃ (D.id₂ (binCompRaw T g₃ f₃)) id_a))
            (D.eqToHom₂ hBin3)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl hA3 hBin3).symm.trans
      (s2_conj_transport_eq D rfl hA3 hBin3 hBin3 (G.whiskerR₃_id (binCompRaw T g₃ f₃) id_a).symm))
  have hCompGF : (((st T).hom a c).comp₁ (y₂_st T (T.comp₂ β₂ α₂)) (y₂_st T (T.comp₂ β₁ α₁))).1 =
      s2TransportHom D rfl rfl (G.whiskerR₂ (D.comp₁ (y₂ T (T.comp₂ β₂ α₂)) (y₂ T (T.comp₂ β₁ α₁))) id_a) :=
    (G.whiskerR₂_comp (y₂ T (T.comp₂ β₂ α₂)) (y₂ T (T.comp₂ β₁ α₁)) id_a).symm
  have hY3F :
      y₃_path T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)) =
      D.vcomp (D.eqToHom₂ rfl)
        (D.vcomp (s2TransportHom2 D rfl rfl
            (G.whiskerR₃ (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁))) id_a))
          (D.eqToHom₂ rfl)) := by
    change G.whiskerR₃ _ id_a = D.vcomp (D.id₂ _) (D.vcomp (G.whiskerR₃ _ id_a) (D.id₂ _))
    rw [D.id_vcomp, D.vcomp_id]
  let fMapComp : ((st T).hom a c).Hom2
      (((st T).hom a c).comp₁ (y₂_st T (T.comp₂ β₂ α₂)) (y₂_st T (T.comp₂ β₁ α₁)))
      (y₂_st T (T.comp₂ ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))) :=
    ((st T).hom a c).vcomp
      (y₃_path T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
      ((stToFun T a c).mapCompHom (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
  let fMapCompRaw := D.vcomp
    (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
    (y₂_vcomp_hom T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
  have hF_mapComp :=
    (st_vcomp_conj T
      (y₃_path T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
      ((stToFun T a c).mapCompHom (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
      rfl rfl hCompGF rfl rfl
      (G.whiskerR₃ (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁))) id_a)
      (G.whiskerR₃ (y₂_vcomp_hom T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁)) id_a)
      hY3F (stToFun_compHom_conj T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))).trans
      (s2_conj_transport_eq D rfl rfl hCompGF rfl
        (G.whiskerR₃_vcomp (y₃ T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
          (y₂_vcomp_hom T (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁)) id_a).symm)
  have hLHS_h := st_hcomp_conj_whiskerR T
    (((st T).hom a c).id₂ (stBinCompTo T g₃ f₃)) fMapComp
    id_a rfl rfl hA3 hBin3 hBin3 hCompGF rfl
    (D.id₂ (binCompRaw T g₃ f₃)) fMapCompRaw
    hIdBin3 hF_mapComp (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁)
    (yonedaComp_src_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
  exact (st_vcomp_conj T
      (yonedaCompNatHom T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo T g₃ f₃)) fMapComp)
      rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁)
      (yonedaComp_src_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (G.whiskerR₃ (yonedaCompNatRaw T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)) id_a)
      (G.whiskerR₃ (D.hcomp (D.id₂ (binCompRaw T g₃ f₃)) fMapCompRaw) id_a)
      (yonedaCompNatHom_eq_G T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)) hLHS_h).trans
      (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁)
        (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
        (G.whiskerR₃_vcomp (yonedaCompNatRaw T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)) _ id_a).symm)

set_option maxHeartbeats 600000 in
private theorem yonedaCompNat_comp_rhs_bot (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let K := (st T).hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
    let bin₁ := stBinCompTo T g₁ f₁
    let bin₂ := stBinCompTo T g₂ f₂
    let bin₃ := stBinCompTo T g₃ f₃
    let F_m₁ := y₂_st T (T.comp₂ β₁ α₁)
    let F_m₂ := y₂_st T (T.comp₂ β₂ α₂)
    let G_m₁ := (st T).interSrc (y₂_st T β₁) (y₂_st T α₁)
    let G_m₂ := (st T).interSrc (y₂_st T β₂) (y₂_st T α₂)
    let bin₁R := binCompRaw T g₁ f₁
    let bin₂R := binCompRaw T g₂ f₂
    let bin₃R := binCompRaw T g₃ f₃
    let F_m₁R := y₂ T (T.comp₂ β₁ α₁)
    let F_m₂R := y₂ T (T.comp₂ β₂ α₂)
    let G_m₁R := G.interSrc (y₂ T β₁) (y₂ T α₁)
    let G_m₂R := G.interSrc (y₂ T β₂) (y₂ T α₂)
    K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ G_m₁ bin₁).symm)
      (K.vcomp (K.hcomp (K.id₂ G_m₂) (yonedaCompNatHom T β₁ α₁))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ bin₂ F_m₁))
          (K.vcomp (K.hcomp (yonedaCompNatHom T β₂ α₂) (K.id₂ F_m₁))
            (K.eqToHom₂ (K.assoc₁ bin₃ F_m₂ F_m₁).symm)))) =
    D.vcomp (D.eqToHom₂ (yonedaComp_comp_bot_tgt_eq T β₂ β₁ α₂ α₁).symm)
      (D.vcomp
        (s2TransportHom2 D rfl hA3
          (G.whiskerR₃
            (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R G_m₁R bin₁R).symm)
              (D.vcomp (D.hcomp (D.id₂ G_m₂R) (yonedaCompNatRaw T β₁ α₁))
                (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R bin₂R F_m₁R))
                  (D.vcomp (D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁R))
                    (D.eqToHom₂ (D.assoc₁ bin₃R F_m₂R F_m₁R).symm)))))
            id_a))
        (D.eqToHom₂ (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let K := (st T).hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA2 := (G.assoc₁ (y₁ T g₂) (y₁ T f₂) id_a).symm
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  let bin₁ := stBinCompTo T g₁ f₁
  let bin₂ := stBinCompTo T g₂ f₂
  let bin₃ := stBinCompTo T g₃ f₃
  let F_m₁ := y₂_st T (T.comp₂ β₁ α₁)
  let F_m₂ := y₂_st T (T.comp₂ β₂ α₂)
  let G_m₁ := (st T).interSrc (y₂_st T β₁) (y₂_st T α₁)
  let G_m₂ := (st T).interSrc (y₂_st T β₂) (y₂_st T α₂)
  let bin₁R := binCompRaw T g₁ f₁
  let bin₂R := binCompRaw T g₂ f₂
  let bin₃R := binCompRaw T g₃ f₃
  let F_m₁R := y₂ T (T.comp₂ β₁ α₁)
  let F_m₂R := y₂ T (T.comp₂ β₂ α₂)
  let G_m₁R := G.interSrc (y₂ T β₁) (y₂ T α₁)
  let G_m₂R := G.interSrc (y₂ T β₂) (y₂ T α₂)
  have h1 : (K.comp₁ (K.comp₁ bin₃ F_m₂) F_m₁).1 =
      s2TransportHom D rfl hA3 (G.whiskerR₂ (D.comp₁ (D.comp₁ bin₃R F_m₂R) F_m₁R) id_a) :=
    (st_comp₁_val T (K.comp₁ bin₃ F_m₂) F_m₁).trans
      ((congr (congrArg D.comp₁ (yonedaComp_src_eq T β₂ α₂)) rfl).trans
        ((s2TransportHom_comp₁ D rfl rfl hA3
            (G.whiskerR₂ (D.comp₁ bin₃R F_m₂R) id_a) (G.whiskerR₂ F_m₁R id_a)).trans
          (congrArg (s2TransportHom D rfl hA3) (G.whiskerR₂_comp _ _ id_a).symm)))
  have h2 : (K.comp₁ (K.comp₁ G_m₂ bin₂) F_m₁).1 =
      s2TransportHom D rfl hA3 (G.whiskerR₂ (D.comp₁ (D.comp₁ G_m₂R bin₂R) F_m₁R) id_a) :=
    (st_comp₁_val T (K.comp₁ G_m₂ bin₂) F_m₁).trans
      ((congr (congrArg D.comp₁ (yonedaComp_tgt_eq T β₂ α₂)) rfl).trans
        ((s2TransportHom_comp₁ D rfl rfl hA3
            (G.whiskerR₂ (D.comp₁ G_m₂R bin₂R) id_a) (G.whiskerR₂ F_m₁R id_a)).trans
          (congrArg (s2TransportHom D rfl hA3) (G.whiskerR₂_comp _ _ id_a).symm)))
  have h3 : (K.comp₁ G_m₂ (K.comp₁ bin₂ F_m₁)).1 =
      s2TransportHom D rfl hA3 (G.whiskerR₂ (D.comp₁ G_m₂R (D.comp₁ bin₂R F_m₁R)) id_a) :=
    (st_comp₁_val T G_m₂ (K.comp₁ bin₂ F_m₁)).trans
      ((congr (congrArg D.comp₁ (st_interSrc_y₂_eq T β₂ α₂)) (yonedaComp_src_eq T β₁ α₁)).trans
        ((s2TransportHom_comp₁ D rfl hA2 hA3
            (G.whiskerR₂ G_m₂R id_a) (G.whiskerR₂ (D.comp₁ bin₂R F_m₁R) id_a)).trans
          (congrArg (s2TransportHom D rfl hA3) (G.whiskerR₂_comp _ _ id_a).symm)))
  have h4 : (K.comp₁ G_m₂ (K.comp₁ G_m₁ bin₁)).1 =
      s2TransportHom D rfl hA3 (G.whiskerR₂ (D.comp₁ G_m₂R (D.comp₁ G_m₁R bin₁R)) id_a) :=
    (st_comp₁_val T G_m₂ (K.comp₁ G_m₁ bin₁)).trans
      ((congr (congrArg D.comp₁ (st_interSrc_y₂_eq T β₂ α₂)) (yonedaComp_tgt_eq T β₁ α₁)).trans
        ((s2TransportHom_comp₁ D rfl hA2 hA3
            (G.whiskerR₂ G_m₂R id_a) (G.whiskerR₂ (D.comp₁ G_m₁R bin₁R) id_a)).trans
          (congrArg (s2TransportHom D rfl hA3) (G.whiskerR₂_comp _ _ id_a).symm)))
  have h5 := yonedaComp_comp_bot_tgt_eq T β₂ β₁ α₂ α₁
  have hIdF1 : K.id₂ F_m₁ =
      D.vcomp (D.eqToHom₂ rfl)
        (D.vcomp (s2TransportHom2 D rfl rfl (G.whiskerR₃ (D.id₂ F_m₁R) id_a)) (D.eqToHom₂ rfl)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl rfl rfl).symm.trans
      (s2_conj_transport_eq D rfl rfl rfl rfl (G.whiskerR₃_id _ id_a).symm))
  have hIdG2 : K.id₂ G_m₂ =
      D.vcomp (D.eqToHom₂ (st_interSrc_y₂_eq T β₂ α₂).symm)
        (D.vcomp (s2TransportHom2 D hA2 hA3 (G.whiskerR₃ (D.id₂ G_m₂R) id_a))
          (D.eqToHom₂ (st_interSrc_y₂_eq T β₂ α₂))) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D hA2 hA3 (st_interSrc_y₂_eq T β₂ α₂)).symm.trans
      (s2_conj_transport_eq D hA2 hA3 (st_interSrc_y₂_eq T β₂ α₂) (st_interSrc_y₂_eq T β₂ α₂)
        (G.whiskerR₃_id _ id_a).symm))
  have hS1 : K.eqToHom₂ (K.assoc₁ bin₃ F_m₂ F_m₁).symm =
      D.vcomp (D.eqToHom₂ h1.symm)
        (D.vcomp (s2TransportHom2 D rfl hA3 (G.whiskerR₃ (D.eqToHom₂ (D.assoc₁ bin₃R F_m₂R F_m₁R).symm) id_a))
          (D.eqToHom₂ (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁))) :=
    (st_eqToHom₂_eq T _).trans
      ((s2_conj_transport_eqToHom₂ D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h1 _
          (congrArg (fun m => G.whiskerR₂ m id_a) (D.assoc₁ bin₃R F_m₂R F_m₁R).symm)).trans
        (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h1
          (gray_whiskerR₃_eqToHom₂ G _ id_a).symm))
  have hS2 := st_hcomp_conj_whiskerR T (yonedaCompNatHom T β₂ α₂) (K.id₂ F_m₁)
    id_a rfl rfl hA3 (yonedaComp_src_eq T β₂ α₂) (yonedaComp_tgt_eq T β₂ α₂) rfl rfl
    (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁R)
    (yonedaCompNatHom_eq_G T β₂ α₂) hIdF1 h1 h2
  have hS3 : K.eqToHom₂ (K.assoc₁ G_m₂ bin₂ F_m₁) =
      D.vcomp (D.eqToHom₂ h3.symm)
        (D.vcomp (s2TransportHom2 D rfl hA3 (G.whiskerR₃ (D.eqToHom₂ (D.assoc₁ G_m₂R bin₂R F_m₁R)) id_a))
          (D.eqToHom₂ h2)) :=
    (st_eqToHom₂_eq T _).trans
      ((s2_conj_transport_eqToHom₂ D rfl hA3 h2 h3 _
          (congrArg (fun m => G.whiskerR₂ m id_a) (D.assoc₁ G_m₂R bin₂R F_m₁R))).trans
        (s2_conj_transport_eq D rfl hA3 h2 h3 (gray_whiskerR₃_eqToHom₂ G _ id_a).symm))
  have hS4 := st_hcomp_conj_whiskerR T (K.id₂ G_m₂) (yonedaCompNatHom T β₁ α₁)
    id_a rfl hA2 hA3 (st_interSrc_y₂_eq T β₂ α₂) (st_interSrc_y₂_eq T β₂ α₂)
    (yonedaComp_src_eq T β₁ α₁) (yonedaComp_tgt_eq T β₁ α₁)
    (D.id₂ G_m₂R) (yonedaCompNatRaw T β₁ α₁)
    hIdG2 (yonedaCompNatHom_eq_G T β₁ α₁) h3 h4
  have hS5 : K.eqToHom₂ (K.assoc₁ G_m₂ G_m₁ bin₁).symm =
      D.vcomp (D.eqToHom₂ h5.symm)
        (D.vcomp (s2TransportHom2 D rfl hA3 (G.whiskerR₃ (D.eqToHom₂ (D.assoc₁ G_m₂R G_m₁R bin₁R).symm) id_a))
          (D.eqToHom₂ h4)) :=
    (st_eqToHom₂_eq T _).trans
      ((s2_conj_transport_eqToHom₂ D rfl hA3 h4 h5 _
          (congrArg (fun m => G.whiskerR₂ m id_a) (D.assoc₁ G_m₂R G_m₁R bin₁R).symm)).trans
        (s2_conj_transport_eq D rfl hA3 h4 h5 (gray_whiskerR₃_eqToHom₂ G _ id_a).symm))
  let s1 := K.eqToHom₂ (K.assoc₁ bin₃ F_m₂ F_m₁).symm
  let s2 := K.hcomp (yonedaCompNatHom T β₂ α₂) (K.id₂ F_m₁)
  let s3 := K.eqToHom₂ (K.assoc₁ G_m₂ bin₂ F_m₁)
  let s4 := K.hcomp (K.id₂ G_m₂) (yonedaCompNatHom T β₁ α₁)
  let s5 := K.eqToHom₂ (K.assoc₁ G_m₂ G_m₁ bin₁).symm
  let r1 := D.eqToHom₂ (D.assoc₁ bin₃R F_m₂R F_m₁R).symm
  let r2 := D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁R)
  let r3 := D.eqToHom₂ (D.assoc₁ G_m₂R bin₂R F_m₁R)
  let r4 := D.hcomp (D.id₂ G_m₂R) (yonedaCompNatRaw T β₁ α₁)
  let r5 := D.eqToHom₂ (D.assoc₁ G_m₂R G_m₁R bin₁R).symm
  have hV12 := (st_vcomp_conj T s2 s1 rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h1 h2
    (G.whiskerR₃ r2 id_a) (G.whiskerR₃ r1 id_a) hS2 hS1).trans
    (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h2 (G.whiskerR₃_vcomp r2 r1 id_a).symm)
  have hV123 := (st_vcomp_conj T s3 (K.vcomp s2 s1) rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h2 h3
    (G.whiskerR₃ r3 id_a) (G.whiskerR₃ (D.vcomp r2 r1) id_a) hS3 hV12).trans
    (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h3
      (G.whiskerR₃_vcomp r3 (D.vcomp r2 r1) id_a).symm)
  have hV1234 := (st_vcomp_conj T s4 (K.vcomp s3 (K.vcomp s2 s1)) rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h3 h4
    (G.whiskerR₃ r4 id_a) (G.whiskerR₃ (D.vcomp r3 (D.vcomp r2 r1)) id_a) hS4 hV123).trans
    (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h4
      (G.whiskerR₃_vcomp r4 (D.vcomp r3 (D.vcomp r2 r1)) id_a).symm)
  exact (st_vcomp_conj T s5 (K.vcomp s4 (K.vcomp s3 (K.vcomp s2 s1))) rfl hA3
    (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h4 h5
    (G.whiskerR₃ r5 id_a) (G.whiskerR₃ (D.vcomp r4 (D.vcomp r3 (D.vcomp r2 r1))) id_a) hS5 hV1234).trans
    (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁) h5
      (G.whiskerR₃_vcomp r5 (D.vcomp r4 (D.vcomp r3 (D.vcomp r2 r1))) id_a).symm)

private theorem yonedaCompNat_comp_rhs (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let G := diagramGray (gpsDiagData T)
    let D := G.hom a c
    let K := (st T).hom a c
    let id_a : G.Hom₁ a a := G.id₁ a
    let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
    let bin₁ := stBinCompTo T g₁ f₁
    let bin₂ := stBinCompTo T g₂ f₂
    let bin₃ := stBinCompTo T g₃ f₃
    let F_m₁ := y₂_st T (T.comp₂ β₁ α₁)
    let F_m₂ := y₂_st T (T.comp₂ β₂ α₂)
    let G_m₁ := (st T).interSrc (y₂_st T β₁) (y₂_st T α₁)
    let G_m₂ := (st T).interSrc (y₂_st T β₂) (y₂_st T α₂)
    let gMapComp := K.vcomp
      (K.hcomp ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
        ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁)))
      (GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))
    let bin₁R := binCompRaw T g₁ f₁
    let bin₂R := binCompRaw T g₂ f₂
    let bin₃R := binCompRaw T g₃ f₃
    let F_m₁R := y₂ T (T.comp₂ β₁ α₁)
    let F_m₂R := y₂ T (T.comp₂ β₂ α₂)
    let G_m₁R := G.interSrc (y₂ T β₁) (y₂ T α₁)
    let G_m₂R := G.interSrc (y₂ T β₂) (y₂ T α₂)
    let gMapCompRaw := D.vcomp
      (D.hcomp (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
        (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)))
      (GrayCategory.compMapCompHom G (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))
    K.vcomp (K.hcomp gMapComp (K.id₂ bin₁))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ G_m₁ bin₁).symm)
        (K.vcomp (K.hcomp (K.id₂ G_m₂) (yonedaCompNatHom T β₁ α₁))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ bin₂ F_m₁))
            (K.vcomp (K.hcomp (yonedaCompNatHom T β₂ α₂) (K.id₂ F_m₁))
              (K.eqToHom₂ (K.assoc₁ bin₃ F_m₂ F_m₁).symm))))) =
    D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)).symm)
      (D.vcomp
        (s2TransportHom2 D rfl hA3
          (G.whiskerR₃
            (D.vcomp (D.hcomp gMapCompRaw (D.id₂ bin₁R))
              (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R G_m₁R bin₁R).symm)
                (D.vcomp (D.hcomp (D.id₂ G_m₂R) (yonedaCompNatRaw T β₁ α₁))
                  (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R bin₂R F_m₁R))
                    (D.vcomp (D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁R))
                      (D.eqToHom₂ (D.assoc₁ bin₃R F_m₂R F_m₁R).symm))))))
            id_a))
        (D.eqToHom₂ (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let K := (st T).hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA1 := (G.assoc₁ (y₁ T g₁) (y₁ T f₁) id_a).symm
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  let bin₁ := stBinCompTo T g₁ f₁
  let bin₂ := stBinCompTo T g₂ f₂
  let bin₃ := stBinCompTo T g₃ f₃
  let F_m₁ := y₂_st T (T.comp₂ β₁ α₁)
  let F_m₂ := y₂_st T (T.comp₂ β₂ α₂)
  let G_m₁ := (st T).interSrc (y₂_st T β₁) (y₂_st T α₁)
  let G_m₂ := (st T).interSrc (y₂_st T β₂) (y₂_st T α₂)
  let gMapComp := K.vcomp
    (K.hcomp ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
      ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁)))
    (GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))
  let bin₁R := binCompRaw T g₁ f₁
  let bin₂R := binCompRaw T g₂ f₂
  let bin₃R := binCompRaw T g₃ f₃
  let F_m₁R := y₂ T (T.comp₂ β₁ α₁)
  let F_m₂R := y₂ T (T.comp₂ β₂ α₂)
  let G_m₁R := G.interSrc (y₂ T β₁) (y₂ T α₁)
  let G_m₂R := G.interSrc (y₂ T β₂) (y₂ T α₂)
  let gMapCompRaw := D.vcomp
    (D.hcomp (G.whiskerR₃ (y₂_vcomp_hom T β₂ β₁) (y₁ T f₃))
      (G.whiskerL₃ (y₁ T g₁) (y₂_vcomp_hom T α₂ α₁)))
    (GrayCategory.compMapCompHom G (y₂ T β₂) (y₂ T β₁) (y₂ T α₂) (y₂ T α₁))
  have hBin1 := stBinCompTo_val T g₁ f₁
  have hIdBin1 : K.id₂ bin₁ =
      D.vcomp (D.eqToHom₂ hBin1.symm)
        (D.vcomp (s2TransportHom2 D rfl hA1 (G.whiskerR₃ (D.id₂ bin₁R) id_a))
          (D.eqToHom₂ hBin1)) :=
    (st_id₂_eq T _).trans ((s2_conj_transport_id D rfl hA1 hBin1).symm.trans
      (s2_conj_transport_eq D rfl hA1 hBin1 hBin1 (G.whiskerR₃_id _ id_a).symm))
  have hTop := st_hcomp_conj_whiskerR T gMapComp (K.id₂ bin₁)
    id_a rfl hA1 hA3
    (st_compMap_src_eq T β₂ β₁ α₂ α₁)
    (st_interSrc_y₂_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
    hBin1 hBin1 gMapCompRaw (D.id₂ bin₁R)
    (st_gMapComp_conj T β₂ β₁ α₂ α₁) hIdBin1
    (yonedaComp_comp_bot_tgt_eq T β₂ β₁ α₂ α₁)
    (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
  let bot := K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ G_m₁ bin₁).symm)
    (K.vcomp (K.hcomp (K.id₂ G_m₂) (yonedaCompNatHom T β₁ α₁))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ G_m₂ bin₂ F_m₁))
        (K.vcomp (K.hcomp (yonedaCompNatHom T β₂ α₂) (K.id₂ F_m₁))
          (K.eqToHom₂ (K.assoc₁ bin₃ F_m₂ F_m₁).symm))))
  let botR := D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R G_m₁R bin₁R).symm)
    (D.vcomp (D.hcomp (D.id₂ G_m₂R) (yonedaCompNatRaw T β₁ α₁))
      (D.vcomp (D.eqToHom₂ (D.assoc₁ G_m₂R bin₂R F_m₁R))
        (D.vcomp (D.hcomp (yonedaCompNatRaw T β₂ α₂) (D.id₂ F_m₁R))
          (D.eqToHom₂ (D.assoc₁ bin₃R F_m₂R F_m₁R).symm))))
  exact (st_vcomp_conj T (K.hcomp gMapComp (K.id₂ bin₁)) bot rfl hA3
    (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁)
    (yonedaComp_comp_bot_tgt_eq T β₂ β₁ α₂ α₁)
    (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
    (G.whiskerR₃ (D.hcomp gMapCompRaw (D.id₂ bin₁R)) id_a)
    (G.whiskerR₃ botR id_a)
    hTop (yonedaCompNat_comp_rhs_bot T β₂ β₁ α₂ α₁)).trans
    (s2_conj_transport_eq D rfl hA3 (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁)
      (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (G.whiskerR₃_vcomp (D.hcomp gMapCompRaw (D.id₂ bin₁R)) botR id_a).symm)

theorem yonedaCompNat_comp (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} {f₁ f₂ f₃ : T.Hom₁ a b}
    (β₂ : T.Hom₂ g₂ g₃) (β₁ : T.Hom₂ g₁ g₂)
    (α₂ : T.Hom₂ f₂ f₃) (α₁ : T.Hom₂ f₁ f₂) :
    let bin₁ := stBinCompTo T g₁ f₁
    let bin₂ := stBinCompTo T g₂ f₂
    let bin₃ := stBinCompTo T g₃ f₃
    let F_m₁ := y₂_st T (T.comp₂ β₁ α₁)
    let F_m₂ := y₂_st T (T.comp₂ β₂ α₂)
    let G_m₁ := (st T).interSrc (y₂_st T β₁) (y₂_st T α₁)
    let G_m₂ := (st T).interSrc (y₂_st T β₂) (y₂_st T α₂)
    let fMapComp : ((st T).hom a c).Hom2 (((st T).hom a c).comp₁ F_m₂ F_m₁)
        (y₂_st T (T.comp₂ ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))) :=
      ((st T).hom a c).vcomp
        (y₃_path T ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₃, f₃)) (β₂, α₂) (β₁, α₁)))
        ((stToFun T a c).mapCompHom (T.comp₂ β₂ α₂) (T.comp₂ β₁ α₁))
    let gMapComp := ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp ((st T).whiskerR₃ ((stToFun T b c).mapCompHom β₂ β₁) (.cons f₃ .nil))
        ((st T).whiskerL₃ (.cons g₁ .nil) ((stToFun T a b).mapCompHom α₂ α₁)))
      (GrayCategory.compMapCompHom (st T) (y₂_st T β₂) (y₂_st T β₁) (y₂_st T α₂) (y₂_st T α₁))
    ((st T).hom a c).vcomp (yonedaCompNatHom T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁))
      (((st T).hom a c).hcomp (((st T).hom a c).id₂ bin₃) fMapComp) =
    ((st T).hom a c).vcomp (((st T).hom a c).hcomp gMapComp (((st T).hom a c).id₂ bin₁))
      (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ (((st T).hom a c).assoc₁ G_m₂ G_m₁ bin₁).symm)
        (((st T).hom a c).vcomp (((st T).hom a c).hcomp (((st T).hom a c).id₂ G_m₂) (yonedaCompNatHom T β₁ α₁))
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ (((st T).hom a c).assoc₁ G_m₂ bin₂ F_m₁))
            (((st T).hom a c).vcomp (((st T).hom a c).hcomp (yonedaCompNatHom T β₂ α₂) (((st T).hom a c).id₂ F_m₁))
              (((st T).hom a c).eqToHom₂ (((st T).hom a c).assoc₁ bin₃ F_m₂ F_m₁).symm))))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a : G.Hom₁ a a := G.id₁ a
  let hA3 := (G.assoc₁ (y₁ T g₃) (y₁ T f₃) id_a).symm
  have hL := yonedaCompNat_comp_lhs T β₂ β₁ α₂ α₁
  have hR := yonedaCompNat_comp_rhs T β₂ β₁ α₂ α₁
  have hM :=
    congrArg (fun m =>
      D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T ((T.hom b c).comp₁ β₂ β₁) ((T.hom a b).comp₁ α₂ α₁)).symm)
        (D.vcomp (s2TransportHom2 D rfl hA3 (G.whiskerR₃ m id_a))
          (D.eqToHom₂ (yonedaComp_comp_src_eq T β₂ β₁ α₂ α₁))))
      (yonedaCompNatRaw_comp T β₂ β₁ α₂ α₁)
  exact hL.trans (hM.trans hR.symm)

/-! ### Part 5: `yonedaCompInv`, `yonedaCompAdj` (`χ`), and `yonedaTrihomData` -/

/-- Inverse compositor pseudonatural transformation
`(stToFun T a c).comp (T.comp a b c) ⇒ ((GrayCategory.toGPSTricategory (st T)).comp a b c).comp ((stToFun T b c).prod (stToFun T a b))`
with component `stBinCompTo T g f`. -/
def yonedaCompInv (T : GPSTricategory) (a b c : T.Obj) :
    PseudonaturalTrans
      ((stToFun T a c).comp (T.comp a b c))
      (((GrayCategory.toGPSTricategory (st T)).comp a b c).comp
        ((stToFun T b c).prod (stToFun T a b))) where
  app := fun (g, f) => stBinCompTo T g f
  natHom := fun (β, α) => yonedaCompNatHom T β α
  natInv := fun (β, α) => yonedaCompNatInv T β α
  nat_inv_hom := fun (β, α) => by
    dsimp only [Pseudofunctor.comp, stToFun]
    exact yonedaCompNat_inv_hom T β α
  nat_hom_inv := fun (β, α) => by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, stToFun,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GrayCategory.compPseudofunctor]
    exact yonedaCompNat_hom_inv T β α
  nat_naturality := fun (Ψ, Φ) => by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GrayCategory.compPseudofunctor,
      Bicategory.ofStrict2Cat, Bicategory.prod]
    exact (yonedaCompNat_naturality T Ψ Φ).symm
  nat_id := fun (g, f) => by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GrayCategory.compPseudofunctor,
      Bicategory.ofStrict2Cat, Bicategory.prod]
    exact yonedaCompNat_id T g f
  nat_comp := fun (β₂, α₂) (β₁, α₁) => by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GrayCategory.compPseudofunctor,
      Bicategory.ofStrict2Cat, Bicategory.prod]
    exact yonedaCompNat_comp T β₂ β₁ α₂ α₁

/-- Forward compositor pseudonatural adjoint equivalence (inverse direction). -/
def yonedaCompAdjFwd (T : GPSTricategory) (a b c : T.Obj) :
    PseudonaturalAdjointEquiv
      ((stToFun T a c).comp (T.comp a b c))
      (((GrayCategory.toGPSTricategory (st T)).comp a b c).comp
        ((stToFun T b c).prod (stToFun T a b))) :=
  psNatAdjointEquivOfPointwise (yonedaCompInv T a b c) (fun (g, f) => stBinComp T g f)

/-- Compositor pseudonatural adjoint equivalence `χ` for `yonedaTrihom`. -/
def yonedaCompAdj (T : GPSTricategory) (a b c : T.Obj) :
    PseudonaturalAdjointEquiv
      (((GrayCategory.toGPSTricategory (st T)).comp a b c).comp
        ((stToFun T b c).prod (stToFun T a b)))
      ((stToFun T a c).comp (T.comp a b c)) :=
  (yonedaCompAdjFwd T a b c).symm

/-- Core `TrihomomorphismData` of the Yoneda weak trihomomorphism
`y : T → GrayCategory.toGPSTricategory (st T)`. -/
def yonedaTrihomData (T : GPSTricategory) :
    TrihomomorphismData T (GrayCategory.toGPSTricategory (st T)) where
  mapObj := fun a => a
  mapHom := @fun a b => stToFun T a b
  χ := yonedaCompAdj T
  ι := yonedaUnitAdj T

end TriDHTT
