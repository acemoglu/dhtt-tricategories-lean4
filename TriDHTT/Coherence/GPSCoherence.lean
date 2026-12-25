import TriDHTT.Coherence.GPSLocalBiequivBinComp
import TriDHTT.GrayToGPS

/-!
# Yoneda Trihomomorphism (`yonedaTrihom : T → GrayCategory.toGPSTricategory (st T)`)

Constructs the canonical trihomomorphism from any `GPSTricategory` `T` into the
tricategory associated with its strictified `GrayCategory` `st T`:

1. `yonedaTrihomData` (`mapObj := id`, `mapHom := stToFun T`, `χ`, `ι`)
2. `yonedaTrihomPre` (invertible modifications `ω`, `γ`, `δ` with modification naturality)
3. `yonedaTrihom` (3D associativity and unit coherence axioms `trihom_assoc_coh`, `trihom_unit_coh`)
-/

namespace TriDHTT

/-! ## Section 1: Unitor Pseudonatural Adjoint Equivalence `ι` -/

section YonedaUnit

/-- Generic pseudonatural transformation out of `Bicategory.terminal` into a strict
2-category `G.hom a a`, from any pseudofunctor `F` to `GrayCategory.unitPseudofunctor G a`. -/
def psNatFromTerminalToUnit (G : GrayCategory) (a : G.Obj)
    (F : Pseudofunctor Bicategory.terminal (Bicategory.ofStrict2Cat (G.hom a a)))
    (u : (G.hom a a).Hom (F.mapObj ()) (G.id₁ a)) :
    PseudonaturalTrans F (G.unitPseudofunctor a) where
  app := fun _ => u
  natHom := fun {x y} f =>
    match x, y, f with
    | (), (), () =>
      let S := G.hom a a
      S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
        (S.vcomp (S.eqToHom₂ (S.comp₁_id u))
                 (S.hcomp (S.id₂ u) (F.mapIdInv ())))
  natInv := fun {x y} f =>
    match x, y, f with
    | (), (), () =>
      let S := G.hom a a
      S.vcomp (S.hcomp (S.id₂ u) (F.mapIdHom ()))
        (S.vcomp (S.eqToHom₂ (S.comp₁_id u).symm)
                 (S.eqToHom₂ (S.id_comp₁ u)))
  nat_inv_hom := fun {x y} f =>
    match x, y, f with
    | (), (), () => by
      let S := G.hom a a
      have hhi : S.vcomp (F.mapIdHom ()) (F.mapIdInv ()) = S.id₂ (F.mapHom ()) :=
        F.mapId_hom_inv ()
      change S.vcomp
        (S.vcomp (S.hcomp (S.id₂ u) (F.mapIdHom ()))
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u).symm) (S.eqToHom₂ (S.id_comp₁ u))))
        (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ())))) = S.id₂ _
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.eqToHom₂ (S.id_comp₁ u)),
          Strict2Cat.vcomp_eqToHom₂_cancel_right, S.id_vcomp,
          ← S.vcomp_assoc (S.eqToHom₂ (S.comp₁_id u).symm),
          Strict2Cat.vcomp_eqToHom₂_cancel_left, S.id_vcomp,
          ← Strict2Cat.hL_vcomp, hhi, S.hcomp_id]
  nat_hom_inv := fun {x y} f =>
    match x, y, f with
    | (), (), () => by
      let S := G.hom a a
      have hih : S.vcomp (F.mapIdInv ()) (F.mapIdHom ()) = S.id₂ (S.id₁ (F.mapObj ())) :=
        F.mapId_inv_hom ()
      change S.vcomp
        (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
        (S.vcomp (S.hcomp (S.id₂ u) (F.mapIdHom ()))
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u).symm) (S.eqToHom₂ (S.id_comp₁ u)))) = S.id₂ _
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.hcomp (S.id₂ u) (F.mapIdInv ())),
          ← Strict2Cat.hL_vcomp, hih, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.eqToHom₂ (S.comp₁_id u)),
          Strict2Cat.vcomp_eqToHom₂_cancel_right, S.id_vcomp,
          Strict2Cat.vcomp_eqToHom₂_cancel_left]
  nat_naturality := fun {x y} {f g} α =>
    match x, y, f, g, α with
    | (), (), (), (), () => by
      let S := G.hom a a
      have hid : F.mapHom2 (a := ()) (b := ()) (f := ()) (g := ()) () =
          S.id₂ (F.mapHom (a := ()) (b := ()) ()) :=
        F.map_id₂ (a := ()) (b := ()) ()
      change S.vcomp
        (S.hcomp (S.id₂ (S.id₁ (G.id₁ a))) (S.id₂ u))
        (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ())))) =
        S.vcomp
          (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
            (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
          (S.hcomp (S.id₂ u) (F.mapHom2 (a := ()) (b := ()) (f := ()) (g := ()) ()))
      rw [hid, S.hcomp_id, S.hcomp_id, S.id_vcomp, S.vcomp_id]
  nat_id := fun x =>
    match x with
    | () => by
      let S := G.hom a a
      have hih : S.vcomp (F.mapIdInv ()) (F.mapIdHom ()) = S.id₂ (S.id₁ (F.mapObj ())) :=
        F.mapId_inv_hom ()
      change S.vcomp
        (S.hcomp (S.id₂ (S.id₁ (G.id₁ a))) (S.id₂ u))
        (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm) (S.eqToHom₂ (S.comp₁_id u))) =
        S.vcomp
          (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
            (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
          (S.hcomp (S.id₂ u) (F.mapIdHom ()))
      rw [S.hcomp_id, S.id_vcomp, S.vcomp_assoc, S.vcomp_assoc,
          ← Strict2Cat.hL_vcomp, hih, S.hcomp_id, S.vcomp_id]
  nat_comp := fun {x y z} g f =>
    match x, y, z, g, f with
    | (), (), (), (), () => by
      let S := G.hom a a
      let B := Bicategory.ofStrict2Cat S
      let F1 : S.Hom (F.mapObj ()) (F.mapObj ()) := F.mapHom (a := ()) (b := ()) ()
      have hhi : S.vcomp (F.mapIdHom ()) (F.mapIdInv ()) = S.id₂ F1 :=
        F.mapId_hom_inv ()
      have hlu : S.vcomp (F.mapCompHom (a := ()) (b := ()) (c := ()) () ())
          (S.hcomp (F.mapIdHom ()) (S.id₂ F1)) =
          S.eqToHom₂ (S.id_comp₁ F1) := by
        have h0 := F.map_leftUnitor (a := ()) (b := ()) ()
        have hid : F.mapHom2 (a := ()) (b := ()) (f := ()) (g := ()) () = S.id₂ F1 :=
          F.map_id₂ (a := ()) (b := ()) ()
        change S.vcomp (F.mapHom2 (a := ()) (b := ()) (f := ()) (g := ()) ())
          (S.vcomp (F.mapCompHom (a := ()) (b := ()) (c := ()) () ())
            (S.hcomp (F.mapIdHom ()) (S.id₂ F1))) =
          S.eqToHom₂ (S.id_comp₁ F1) at h0
        rw [hid, S.id_vcomp] at h0
        exact h0
      have hcomp_eq : F.mapCompHom (a := ()) (b := ()) (c := ()) () () =
          S.vcomp (S.eqToHom₂ (S.id_comp₁ F1))
            (S.hcomp (F.mapIdInv ()) (S.id₂ F1)) := by
        have h1 := congrArg (fun m => S.vcomp m (S.hcomp (F.mapIdInv ()) (S.id₂ F1))) hlu
        rw [S.vcomp_assoc, S.interchange, hhi, S.id_vcomp, S.hcomp_id, S.vcomp_id] at h1
        exact h1
      have hcomp_idInv :
          S.vcomp (F.mapIdInv ()) (F.mapCompHom (a := ()) (b := ()) (c := ()) () ()) =
          S.vcomp (S.eqToHom₂ (S.id_comp₁ (S.id₁ (F.mapObj ()))))
            (S.hcomp (F.mapIdInv ()) (F.mapIdInv ())) := by
        rw [hcomp_eq, ← S.vcomp_assoc]
        have hnat : S.vcomp (F.mapIdInv ()) (S.eqToHom₂ (S.id_comp₁ F1)) =
            S.vcomp (S.eqToHom₂ (S.id_comp₁ (S.id₁ (F.mapObj ()))))
              (S.hcomp (S.id₂ (S.id₁ (F.mapObj ()))) (F.mapIdInv ())) :=
          B.leftUnitor_natural (F.mapIdInv ())
        rw [hnat, S.vcomp_assoc, S.interchange, S.id_vcomp, S.vcomp_id]
      change S.vcomp
        (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
          (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
        (S.hcomp (S.id₂ u) (F.mapCompHom (a := ()) (b := ()) (c := ()) () ())) =
        S.vcomp (S.hcomp (S.eqToHom₂ (S.id_comp₁ (S.id₁ (G.id₁ a)))) (S.id₂ u))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.id₁ (G.id₁ a)) (S.id₁ (G.id₁ a)) u).symm)
            (S.vcomp (S.hcomp (S.id₂ (S.id₁ (G.id₁ a)))
                (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
                  (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ())))))
              (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.id₁ (G.id₁ a)) u F1))
                (S.vcomp (S.hcomp
                    (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
                      (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
                    (S.id₂ F1))
                  (S.eqToHom₂ (S.assoc₁ u F1 F1).symm)))))
      have hLHS :
          S.vcomp
            (S.vcomp (S.eqToHom₂ (S.id_comp₁ u).symm)
              (S.vcomp (S.eqToHom₂ (S.comp₁_id u)) (S.hcomp (S.id₂ u) (F.mapIdInv ()))))
            (S.hcomp (S.id₂ u) (F.mapCompHom (a := ()) (b := ()) (c := ()) () ())) =
          S.vcomp (S.eqToHom₂ ((congrArg (S.comp₁ u) (S.id_comp₁ (S.id₁ (F.mapObj ())))).trans
              ((S.comp₁_id u).trans (S.id_comp₁ u).symm)))
            (S.hcomp (S.id₂ u) (S.hcomp (F.mapIdInv ()) (F.mapIdInv ()))) := by
        rw [S.vcomp_assoc, S.vcomp_assoc, ← Strict2Cat.hL_vcomp, hcomp_idInv,
            Strict2Cat.hL_vcomp, Strict2Cat.whiskerL_eqToHom₂,
            ← S.vcomp_assoc (S.eqToHom₂ (S.comp₁_id u)),
            Strict2Cat.vcomp_eqToHom₂_eq,
            ← S.vcomp_assoc (S.eqToHom₂ (S.id_comp₁ u).symm),
            Strict2Cat.vcomp_eqToHom₂_eq]
      rw [hLHS]
      rw [Strict2Cat.whiskerR_eqToHom₂,
          Strict2Cat.hL_vcomp, Strict2Cat.hL_vcomp,
          Strict2Cat.whiskerL_eqToHom₂, Strict2Cat.whiskerL_eqToHom₂,
          Strict2Cat.hR_vcomp, Strict2Cat.hR_vcomp,
          Strict2Cat.whiskerR_eqToHom₂, Strict2Cat.whiskerR_eqToHom₂]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.hcomp (S.id₂ (S.id₁ (G.id₁ a))) (S.hcomp (S.id₂ u) (F.mapIdInv ()))),
          ← Strict2Cat.hcomp_assoc_eq S (S.id₂ (S.id₁ (G.id₁ a))) (S.id₂ u) (F.mapIdInv ()),
          S.vcomp_assoc,
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ (S.id₁ (G.id₁ a))) (S.id₂ u)) (F.mapIdInv ())),
          S.hcomp_id,
          ← Strict2Cat.hcomp_eqToHom₂_left_comm S (S.id_comp₁ u).symm (F.mapIdInv ()),
          S.vcomp_assoc,
          ← S.vcomp_assoc (S.hcomp (S.id₂ u) (F.mapIdInv ())),
          ← Strict2Cat.hcomp_eqToHom₂_left_comm S (S.comp₁_id u) (F.mapIdInv ()),
          S.vcomp_assoc,
          ← S.vcomp_assoc (S.hcomp (S.id₂ (S.comp₁ u (S.id₁ (F.mapObj ())))) (F.mapIdInv ())),
          S.interchange, S.id_vcomp, S.vcomp_id,
          ← Strict2Cat.hcomp_assoc_inv_eq S (S.id₂ u) (F.mapIdInv ()) (F.mapIdInv ())]
      simp only [← S.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Forward unitor pseudonatural transformation
`(stToFun T a a).comp (T.unit a) ⇒ (GrayCategory.toGPSTricategory (st T)).unit a`
with component `stLeftUnitTo T a`. -/
def yonedaUnitInv (T : GPSTricategory) (a : T.Obj) :
    PseudonaturalTrans
      ((stToFun T a a).comp (T.unit a))
      ((GrayCategory.toGPSTricategory (st T)).unit a) :=
  psNatFromTerminalToUnit (st T) a ((stToFun T a a).comp (T.unit a)) (stLeftUnitTo T a)

/-- Forward unitor pseudonatural adjoint equivalence. -/
def yonedaUnitAdjFwd (T : GPSTricategory) (a : T.Obj) :
    PseudonaturalAdjointEquiv
      ((stToFun T a a).comp (T.unit a))
      ((GrayCategory.toGPSTricategory (st T)).unit a) :=
  psNatAdjointEquivOfPointwise (yonedaUnitInv T a) (fun () => stLeftUnit T a)

/-- Unitor pseudonatural adjoint equivalence `ι` for `yonedaTrihom`. -/
def yonedaUnitAdj (T : GPSTricategory) (a : T.Obj) :
    PseudonaturalAdjointEquiv
      ((GrayCategory.toGPSTricategory (st T)).unit a)
      ((stToFun T a a).comp (T.unit a)) :=
  (yonedaUnitAdjFwd T a).symm

end YonedaUnit

/-! ## Section 2: Compositor Pseudonatural Adjoint Equivalence `χ` and `yonedaTrihomData` -/

section YonedaCompHelpers

/-- Generic `Strict2Mod` naturality bridge for `lift23`: lifts a bicategory
naturality equation in `C` to a 3-edge-to-4-edge `strictifyBicat C` equation. -/
theorem s2_lift23_nat_of_bicat (C : Bicategory)
    {x0 x2 x3 x4 x5 y0 y2 y3 y4 y5 : C.Obj}
    {a1 : C.Hom x2 x5} {a2 : C.Hom x0 x2}
    {a1' : C.Hom y2 y5} {a2' : C.Hom y0 y2}
    {b1 : C.Hom x4 x5} {b2 : C.Hom x3 x4} {b3 : C.Hom x0 x3}
    {b1' : C.Hom y4 y5} {b2' : C.Hom y3 y4} {b3' : C.Hom y0 y3}
    {u : C.Hom x0 y0} {v : C.Hom x5 y5}
    {u2 : C.Hom x2 y2} {w2' : C.Hom x3 y3} {w1' : C.Hom x4 y4}
    (m1 : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3)))
    (m2 : C.Hom2 (C.comp₁ a1' a2') (C.comp₁ b1' (C.comp₁ b2' b3')))
    (φa : C.Hom2 (C.comp₁ a2' u) (C.comp₁ u2 a2))
    (ψa : C.Hom2 (C.comp₁ a1' u2) (C.comp₁ v a1))
    (φb3 : C.Hom2 (C.comp₁ b3' u) (C.comp₁ w2' b3))
    (φb2 : C.Hom2 (C.comp₁ b2' w2') (C.comp₁ w1' b2))
    (φb1 : C.Hom2 (C.comp₁ b1' w1') (C.comp₁ v b1))
    (hBicat :
      C.vcomp (C.hcomp (C.id₂ v) m1)
        (C.vcomp (C.assocHom v a1 a2)
          (C.vcomp (C.hcomp ψa (C.id₂ a2))
            (C.vcomp (C.assocInv a1' u2 a2)
              (C.hcomp (C.id₂ a1') φa)))) =
      C.vcomp (C.assocHom v b1 (C.comp₁ b2 b3))
        (C.vcomp (C.hcomp φb1 (C.id₂ (C.comp₁ b2 b3)))
          (C.vcomp (C.assocInv b1' w1' (C.comp₁ b2 b3))
            (C.vcomp (C.hcomp (C.id₂ b1')
                (C.vcomp (C.assocHom w1' b2 b3)
                  (C.vcomp (C.hcomp φb2 (C.id₂ b3)) (C.assocInv b2' w2' b3))))
              (C.vcomp (C.hcomp (C.id₂ b1') (C.hcomp (C.id₂ b2') φb3))
                (C.vcomp (C.hcomp (C.id₂ b1') (C.assocHom b2' b3' u))
                  (C.vcomp (C.assocHom b1' (C.comp₁ b2' b3') u)
                    (C.vcomp (C.hcomp m2 (C.id₂ u))
                      (C.assocInv a1' a2' u))))))))) :
    let S := strictifyBicat C
    let fL1 : S.Hom2 (.cons a1' (.cons a2' (.cons u .nil))) (.cons a1' (.cons u2 (.cons a2 .nil))) :=
      S.hcomp (S.id₂ (.cons a1' .nil)) (lift2 C φa)
    let fL2 : S.Hom2 (.cons a1' (.cons u2 (.cons a2 .nil))) (.cons v (.cons a1 (.cons a2 .nil))) :=
      S.hcomp (lift2 C ψa) (S.id₂ (.cons a2 .nil))
    let fL3 : S.Hom2 (.cons v (.cons a1 (.cons a2 .nil))) (.cons v (.cons b1 (.cons b2 (.cons b3 .nil)))) :=
      S.hcomp (S.id₂ (.cons v .nil)) (lift23 C m1)
    let fR0 : S.Hom2 (.cons a1' (.cons a2' (.cons u .nil))) (.cons b1' (.cons b2' (.cons b3' (.cons u .nil)))) :=
      S.hcomp (lift23 C m2) (S.id₂ (.cons u .nil))
    let fR1 : S.Hom2 (.cons b1' (.cons b2' (.cons b3' (.cons u .nil)))) (.cons b1' (.cons b2' (.cons w2' (.cons b3 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1' .nil)) (S.hcomp (S.id₂ (.cons b2' .nil)) (lift2 C φb3))
    let fR2 : S.Hom2 (.cons b1' (.cons b2' (.cons w2' (.cons b3 .nil)))) (.cons b1' (.cons w1' (.cons b2 (.cons b3 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1' .nil)) (S.hcomp (lift2 C φb2) (S.id₂ (.cons b3 .nil)))
    let fR3 : S.Hom2 (.cons b1' (.cons w1' (.cons b2 (.cons b3 .nil)))) (.cons v (.cons b1 (.cons b2 (.cons b3 .nil)))) :=
      S.hcomp (lift2 C φb1) (S.id₂ (.cons b2 (.cons b3 .nil)))
    S.vcomp fL3 (S.vcomp fL2 fL1) = S.vcomp (S.vcomp fR3 (S.vcomp fR2 fR1)) fR0 := by
  let S := strictifyBicat C
  let fL1 : S.Hom2 (.cons a1' (.cons a2' (.cons u .nil))) (.cons a1' (.cons u2 (.cons a2 .nil))) :=
    S.hcomp (S.id₂ (.cons a1' .nil)) (lift2 C φa)
  let fL2 : S.Hom2 (.cons a1' (.cons u2 (.cons a2 .nil))) (.cons v (.cons a1 (.cons a2 .nil))) :=
    S.hcomp (lift2 C ψa) (S.id₂ (.cons a2 .nil))
  let fL3 : S.Hom2 (.cons v (.cons a1 (.cons a2 .nil))) (.cons v (.cons b1 (.cons b2 (.cons b3 .nil)))) :=
    S.hcomp (S.id₂ (.cons v .nil)) (lift23 C m1)
  let fR0 : S.Hom2 (.cons a1' (.cons a2' (.cons u .nil))) (.cons b1' (.cons b2' (.cons b3' (.cons u .nil)))) :=
    S.hcomp (lift23 C m2) (S.id₂ (.cons u .nil))
  let fR1 : S.Hom2 (.cons b1' (.cons b2' (.cons b3' (.cons u .nil)))) (.cons b1' (.cons b2' (.cons w2' (.cons b3 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1' .nil)) (S.hcomp (S.id₂ (.cons b2' .nil)) (lift2 C φb3))
  let fR2 : S.Hom2 (.cons b1' (.cons b2' (.cons w2' (.cons b3 .nil)))) (.cons b1' (.cons w1' (.cons b2 (.cons b3 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1' .nil)) (S.hcomp (lift2 C φb2) (S.id₂ (.cons b3 .nil)))
  let fR3 : S.Hom2 (.cons b1' (.cons w1' (.cons b2 (.cons b3 .nil)))) (.cons v (.cons b1 (.cons b2 (.cons b3 .nil)))) :=
    S.hcomp (lift2 C φb1) (S.id₂ (.cons b2 (.cons b3 .nil)))
  suffices hConj :
      C.vcomp (r4Hom C v b1 b2 b3) (C.vcomp (S.vcomp fL3 (S.vcomp fL2 fL1)) (r3Inv C a1' a2' u)) =
      C.vcomp (r4Hom C v b1 b2 b3) (C.vcomp (S.vcomp (S.vcomp fR3 (S.vcomp fR2 fR1)) fR0) (r3Inv C a1' a2' u)) by
    have h1 := congrArg (fun z => C.vcomp (r4Inv C v b1 b2 b3) (C.vcomp z (r3Hom C a1' a2' u))) hConj
    simp only [← C.vcomp_assoc, r4_inv_hom, C.id_vcomp] at h1
    simp only [C.vcomp_assoc, r3_inv_hom, C.vcomp_id] at h1
    exact h1
  have hLHS :
      C.vcomp (r4Hom C v b1 b2 b3) (C.vcomp (S.vcomp fL3 (S.vcomp fL2 fL1)) (r3Inv C a1' a2' u)) =
      C.vcomp (C.hcomp (C.id₂ v) m1)
        (C.vcomp (C.assocHom v a1 a2)
          (C.vcomp (C.hcomp ψa (C.id₂ a2))
            (C.vcomp (C.assocInv a1' u2 a2)
              (C.hcomp (C.id₂ a1') φa)))) := by
    have p1 := r4_conj_hcomp_id_lift23 C v m1
    have p2 := r3_conj_hcomp_lift2_id C a2 ψa
    have p3 := r3_conj_hcomp_id_lift2 C a1' φa
    have hRHS_eq :
        C.vcomp (C.hcomp (C.id₂ v) m1)
          (C.vcomp (C.assocHom v a1 a2)
            (C.vcomp (C.hcomp ψa (C.id₂ a2))
              (C.vcomp (C.assocInv a1' u2 a2) (C.hcomp (C.id₂ a1') φa)))) =
        C.vcomp (C.hcomp (C.id₂ v) m1)
          (C.vcomp (C.vcomp (C.assocHom v a1 a2) (C.vcomp (C.hcomp ψa (C.id₂ a2)) (C.assocInv a1' u2 a2)))
            (C.hcomp (C.id₂ a1') φa)) := by
      simp only [C.vcomp_assoc]
    rw [hRHS_eq, ← p1, ← p2, ← p3]
    change C.vcomp (r4Hom C v b1 b2 b3) (C.vcomp (C.vcomp fL3 (C.vcomp fL2 fL1)) (r3Inv C a1' a2' u)) = _
    dsimp only [fL1, fL2, fL3, S, strictifyBicat]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (r3Inv C v a1 a2) (r3Hom C v a1 a2), r3_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (r3Inv C a1' u2 a2) (r3Hom C a1' u2 a2), r3_inv_hom, C.id_vcomp]
  have hRHS :
      C.vcomp (r4Hom C v b1 b2 b3) (C.vcomp (S.vcomp (S.vcomp fR3 (S.vcomp fR2 fR1)) fR0) (r3Inv C a1' a2' u)) =
      C.vcomp (C.assocHom v b1 (C.comp₁ b2 b3))
        (C.vcomp (C.hcomp φb1 (C.id₂ (C.comp₁ b2 b3)))
          (C.vcomp (C.assocInv b1' w1' (C.comp₁ b2 b3))
            (C.vcomp (C.hcomp (C.id₂ b1')
                (C.vcomp (C.assocHom w1' b2 b3)
                  (C.vcomp (C.hcomp φb2 (C.id₂ b3)) (C.assocInv b2' w2' b3))))
              (C.vcomp (C.hcomp (C.id₂ b1') (C.hcomp (C.id₂ b2') φb3))
                (C.vcomp (C.hcomp (C.id₂ b1') (C.assocHom b2' b3' u))
                  (C.vcomp (C.assocHom b1' (C.comp₁ b2' b3') u)
                    (C.vcomp (C.hcomp m2 (C.id₂ u))
                      (C.assocInv a1' a2' u)))))))) := by
    have q1 := r4_conj_hcomp_lift2_id2 C b2 b3 φb1
    have q2 := r4_conj_hcomp_id_lift2_id C b1' b3 φb2
    have q3 := r4_conj_hcomp_id_id_lift2 C b1' b2' φb3
    have q4 := r4_conj_hcomp_lift23_id C u m2
    have hRHS_eq :
        C.vcomp (C.assocHom v b1 (C.comp₁ b2 b3))
          (C.vcomp (C.hcomp φb1 (C.id₂ (C.comp₁ b2 b3)))
            (C.vcomp (C.assocInv b1' w1' (C.comp₁ b2 b3))
              (C.vcomp (C.hcomp (C.id₂ b1')
                  (C.vcomp (C.assocHom w1' b2 b3)
                    (C.vcomp (C.hcomp φb2 (C.id₂ b3)) (C.assocInv b2' w2' b3))))
                (C.vcomp (C.hcomp (C.id₂ b1') (C.hcomp (C.id₂ b2') φb3))
                  (C.vcomp (C.hcomp (C.id₂ b1') (C.assocHom b2' b3' u))
                    (C.vcomp (C.assocHom b1' (C.comp₁ b2' b3') u)
                      (C.vcomp (C.hcomp m2 (C.id₂ u))
                        (C.assocInv a1' a2' u)))))))) =
        C.vcomp
          (C.vcomp (C.assocHom v b1 (C.comp₁ b2 b3))
            (C.vcomp (C.hcomp φb1 (C.id₂ (C.comp₁ b2 b3))) (C.assocInv b1' w1' (C.comp₁ b2 b3))))
          (C.vcomp
            (C.hcomp (C.id₂ b1')
              (C.vcomp (C.assocHom w1' b2 b3)
                (C.vcomp (C.hcomp φb2 (C.id₂ b3)) (C.assocInv b2' w2' b3))))
            (C.vcomp (C.hcomp (C.id₂ b1') (C.hcomp (C.id₂ b2') φb3))
              (C.vcomp (C.hcomp (C.id₂ b1') (C.assocHom b2' b3' u))
                (C.vcomp (C.assocHom b1' (C.comp₁ b2' b3') u)
                  (C.vcomp (C.hcomp m2 (C.id₂ u))
                    (C.assocInv a1' a2' u)))))) := by
      simp only [C.vcomp_assoc]
    rw [hRHS_eq, ← q4, ← q3, ← q2, ← q1]
    change C.vcomp (r4Hom C v b1 b2 b3)
      (C.vcomp (C.vcomp (C.vcomp fR3 (C.vcomp fR2 fR1)) fR0) (r3Inv C a1' a2' u)) = _
    dsimp only [fR0, fR1, fR2, fR3, S, strictifyBicat]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (r4Inv C b1' w1' b2 b3) (r4Hom C b1' w1' b2 b3), r4_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (r4Inv C b1' b2' w2' b3) (r4Hom C b1' b2' w2' b3), r4_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (r4Inv C b1' b2' b3' u) (r4Hom C b1' b2' b3' u), r4_inv_hom, C.id_vcomp]
  rw [hLHS, hRHS]
  exact hBicat

/-- Split `T.comp₂ β γ` into `(β ⊗ id) • (id ⊗ γ)` in `T.hom a c`. -/
def gpsComp2Split (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (γ : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.comp₂ β γ)
           (T.vcomp₂ (T.comp₂ β (T.id₂ f₂)) (T.comp₂ (T.id₂ g₁) γ)) :=
  (T.hom a c).vcomp
    ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₂)) (c := (g₂, f₂))
      (β, T.id₂ f₂) (T.id₂ g₁, γ))
    (T.comp₃ ((T.hom b c).rightUnitorInv β) ((T.hom a b).leftUnitorInv γ))

/-- Merge `(β ⊗ id) • (id ⊗ γ)` back into `T.comp₂ β γ` in `T.hom a c`. -/
def gpsComp2Merge (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (γ : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ β (T.id₂ f₂)) (T.comp₂ (T.id₂ g₁) γ))
           (T.comp₂ β γ) :=
  (T.hom a c).vcomp
    (T.comp₃ ((T.hom b c).rightUnitorHom β) ((T.hom a b).leftUnitorHom γ))
    ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₁, f₂)) (c := (g₂, f₂))
      (β, T.id₂ f₂) (T.id₂ g₁, γ))

theorem gpsComp2Merge_split (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (γ : T.Hom₂ f₁ f₂) :
    (T.hom a c).vcomp (gpsComp2Merge T β γ) (gpsComp2Split T β γ) =
      (T.hom a c).id₂ (T.comp₂ β γ) := by
  let B := T.hom a c
  dsimp only [gpsComp2Merge, gpsComp2Split]
  rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp a b c).mapCompHom _ _),
      (T.comp a b c).mapComp_hom_inv, B.id_vcomp]
  have h := ((T.comp a b c).map_vcomp
    (a := (g₁, f₁)) (b := (g₂, f₂))
    (f := (β, γ))
    (g := ((T.hom b c).comp₁ β (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ))
    (h := (β, γ))
    ((T.hom b c).rightUnitorHom β, (T.hom a b).leftUnitorHom γ)
    ((T.hom b c).rightUnitorInv β, (T.hom a b).leftUnitorInv γ)).symm
  dsimp only [Bicategory.prod] at h
  rw [h, (T.hom b c).rightUnitor_hom_inv, (T.hom a b).leftUnitor_hom_inv]
  exact (T.comp a b c).map_id₂ (a := (g₁, f₁)) (b := (g₂, f₂)) (β, γ)

theorem gpsComp2Split_merge (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (γ : T.Hom₂ f₁ f₂) :
    (T.hom a c).vcomp (gpsComp2Split T β γ) (gpsComp2Merge T β γ) =
      (T.hom a c).id₂ (T.vcomp₂ (T.comp₂ β (T.id₂ f₂)) (T.comp₂ (T.id₂ g₁) γ)) := by
  let B := T.hom a c
  dsimp only [gpsComp2Merge, gpsComp2Split]
  rw [B.vcomp_assoc, ← B.vcomp_assoc (T.comp₃ _ _)]
  have h := ((T.comp a b c).map_vcomp
    (a := (g₁, f₁)) (b := (g₂, f₂))
    (f := ((T.hom b c).comp₁ β (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ))
    (g := (β, γ))
    (h := ((T.hom b c).comp₁ β (T.id₂ g₁), (T.hom a b).comp₁ (T.id₂ f₂) γ))
    ((T.hom b c).rightUnitorInv β, (T.hom a b).leftUnitorInv γ)
    ((T.hom b c).rightUnitorHom β, (T.hom a b).leftUnitorHom γ)).symm
  dsimp only [Bicategory.prod] at h
  rw [h, (T.hom b c).rightUnitor_inv_hom, (T.hom a b).leftUnitor_inv_hom,
      (T.comp a b c).map_id₂, B.id_vcomp, (T.comp a b c).mapComp_inv_hom]

/-- Pointwise bicategory 3-cell for `yonedaCompInv.natHom (β, α)` at `(z, x)`. -/
def yonedaCompNatBicat (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    T.Hom₃
      (T.vcomp₂ (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))
      (T.vcomp₂ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x))) :=
  let B := T.hom z c
  B.vcomp
    (B.assocHom (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
      (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x))
    (B.vcomp
      (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ (T.assoc₂ g₁ f₁ x)))
      ((T.assoc z a b c).toFun.natHom
        (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)))

/-- Inverse pointwise bicategory 3-cell for `yonedaCompInv.natInv (β, α)` at `(z, x)`. -/
def yonedaCompNatBicatInv (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    T.Hom₃
      (T.vcomp₂ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
      (T.vcomp₂ (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x))) :=
  let B := T.hom z c
  B.vcomp
    ((T.assoc z a b c).toFun.natInv
      (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
    (B.vcomp
      (B.hcomp (gpsComp2Merge T β (T.comp₂ α (T.id₂ x))) (B.id₂ (T.assoc₂ g₁ f₁ x)))
      (B.assocInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))

theorem yonedaCompNatBicat_inv_hom (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    (T.hom z c).vcomp (yonedaCompNatBicatInv T z β α x) (yonedaCompNatBicat T z β α x) =
      (T.hom z c).id₂ (T.vcomp₂ (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x))) := by
  let B := T.hom z c
  dsimp only [yonedaCompNatBicat, yonedaCompNatBicatInv]
  simp only [(T.hom z c).vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (gpsComp2Merge T _ _) _), B.interchange,
      gpsComp2Merge_split, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      (T.assoc z a b c).toFun.nat_inv_hom]

theorem yonedaCompNatBicat_hom_inv (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    (T.hom z c).vcomp (yonedaCompNatBicat T z β α x) (yonedaCompNatBicatInv T z β α x) =
      (T.hom z c).id₂ (T.vcomp₂ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x))) := by
  let B := T.hom z c
  dsimp only [yonedaCompNatBicat, yonedaCompNatBicatInv]
  simp only [(T.hom z c).vcomp_assoc]
  rw [← (T.hom z c).vcomp_assoc
        ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)),
      (T.assoc z a b c).toFun.nat_hom_inv, (T.hom z c).id_vcomp,
      ← (T.hom z c).vcomp_assoc ((T.hom z c).hcomp (gpsComp2Split T _ _) _), (T.hom z c).interchange,
      gpsComp2Split_merge, (T.hom z c).id_vcomp, (T.hom z c).hcomp_id, (T.hom z c).id_vcomp,
      (T.hom z c).assoc_hom_inv]

/-- Source-side comparison lemma for `yonedaCompNat_app_bicat`: relates `assocSrc` composition
and unitor naturality to `(gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ`. -/
private theorem yonedaCompNat_src_lem (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    {x y : T.Hom₁ z a} (γ : T.Hom₂ x y) :
    let B := T.hom z c
    let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z a)
    let S := (T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))
    let pR2 : Q.Hom ((g₁, f₁), y) ((g₂, f₂), y) := ((β, α), T.id₂ y)
    let pR1 : Q.Hom ((g₁, f₁), x) ((g₁, f₁), y) := ((T.id₂ g₁, T.id₂ f₁), γ)
    let pL2 : Q.Hom ((g₂, f₂), x) ((g₂, f₂), y) := ((T.id₂ g₂, T.id₂ f₂), γ)
    let pL1 : Q.Hom ((g₁, f₁), x) ((g₂, f₂), x) := ((β, α), T.id₂ x)
    let μ : Q.Hom2 (Q.comp₁ pR2 pR1) (Q.comp₁ pL2 pL1) :=
      (((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
        (T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α)),
       (T.hom z a).vcomp ((T.hom z a).rightUnitorInv γ) ((T.hom z a).leftUnitorHom γ))
    B.vcomp (S.mapHom2 μ)
      (B.vcomp (S.mapCompHom pR2 pR1)
        (B.hcomp (B.id₂ (T.comp₂ (T.comp₂ β α) (T.id₂ y))) (gpsBinSrcIsoHom T z g₁ f₁ γ))) =
    B.vcomp (S.mapCompHom pL2 pL1)
      (B.vcomp (B.hcomp (gpsBinSrcIsoHom T z g₂ f₂ γ) (B.id₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x))))
        ((gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ)) := by
  let B := T.hom z c
  let P := (T.hom a c).prod (T.hom z a)
  let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z a)
  let S := (T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))
  let pR2 : Q.Hom ((g₁, f₁), y) ((g₂, f₂), y) := ((β, α), T.id₂ y)
  let pR1 : Q.Hom ((g₁, f₁), x) ((g₁, f₁), y) := ((T.id₂ g₁, T.id₂ f₁), γ)
  let pL2 : Q.Hom ((g₂, f₂), x) ((g₂, f₂), y) := ((T.id₂ g₂, T.id₂ f₂), γ)
  let pL1 : Q.Hom ((g₁, f₁), x) ((g₂, f₂), x) := ((β, α), T.id₂ x)
  have hRU : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        ((T.hom b c).rightUnitorHom β, (T.hom a b).rightUnitorHom α))
      ((T.hom a c).vcomp
        ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂)) (β, α) (T.id₂ g₁, T.id₂ f₁))
        ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdHom (g₁, f₁)))) =
      (T.hom a c).rightUnitorHom (T.comp₂ β α) :=
    (T.comp a b c).map_rightUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  have hLU : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        ((T.hom b c).leftUnitorHom β, (T.hom a b).leftUnitorHom α))
      ((T.hom a c).vcomp
        ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α))
        ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))) =
      (T.hom a c).leftUnitorHom (T.comp₂ β α) :=
    (T.comp a b c).map_leftUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  have hLU' : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        ((T.hom b c).leftUnitorInv β, (T.hom a b).leftUnitorInv α))
      ((T.hom a c).leftUnitorHom (T.comp₂ β α)) =
      (T.hom a c).vcomp
        ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α))
        ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α))) := by
    let AB := (T.hom b c).prod (T.hom a b)
    let m1 : AB.Hom2 (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
        (AB.comp₁ (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α)) :=
      ((T.hom b c).leftUnitorInv β, (T.hom a b).leftUnitorInv α)
    let m2 : AB.Hom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        (AB.comp₁ (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α)) (β, α) :=
      ((T.hom b c).leftUnitorHom β, (T.hom a b).leftUnitorHom α)
    rw [← hLU, ← (T.hom a c).vcomp_assoc, ← (T.comp a b c).map_vcomp m1 m2]
    have hP : AB.vcomp m1 m2 = AB.id₂ (AB.comp₁ (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α)) :=
      Prod.ext ((T.hom b c).leftUnitor_inv_hom β) ((T.hom a b).leftUnitor_inv_hom α)
    rw [hP, (T.comp a b c).map_id₂, (T.hom a c).id_vcomp]
  have hFirst : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
         (T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α)))
      ((T.hom a c).vcomp
        ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂)) (β, α) (T.id₂ g₁, T.id₂ f₁))
        ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdHom (g₁, f₁)))) =
      (T.hom a c).vcomp
        ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α))
        ((T.hom a c).vcomp
          ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))
          ((T.hom a c).vcomp ((T.hom a c).leftUnitorInv (T.comp₂ β α)) ((T.hom a c).rightUnitorHom (T.comp₂ β α)))) := by
    let AB := (T.hom b c).prod (T.hom a b)
    let mL : AB.Hom2 (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
        (AB.comp₁ (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂)) (T.id₂ g₂, T.id₂ f₂) (β, α)) :=
      ((T.hom b c).leftUnitorInv β, (T.hom a b).leftUnitorInv α)
    let mR : AB.Hom2 (a := (g₁, f₁)) (b := (g₂, f₂))
        (AB.comp₁ (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂)) (β, α) (T.id₂ g₁, T.id₂ f₁)) (β, α) :=
      ((T.hom b c).rightUnitorHom β, (T.hom a b).rightUnitorHom α)
    have hSplit :
        (T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂)) (AB.vcomp mL mR) =
        (T.hom a c).vcomp ((T.comp a b c).mapHom2 mL) ((T.comp a b c).mapHom2 mR) :=
      (T.comp a b c).map_vcomp mL mR
    change (T.hom a c).vcomp ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂)) (AB.vcomp mL mR)) _ = _
    rw [hSplit, (T.hom a c).vcomp_assoc, hRU]
    have hStep := congrArg (fun m => (T.hom a c).vcomp m
        ((T.hom a c).vcomp ((T.hom a c).leftUnitorInv (T.comp₂ β α)) ((T.hom a c).rightUnitorHom (T.comp₂ β α)))) hLU'
    simp only [(T.hom a c).vcomp_assoc] at hStep
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom (T.comp₂ β α)),
        (T.hom a c).leftUnitor_hom_inv, (T.hom a c).id_vcomp] at hStep
    exact hStep
  have hNatL :
      B.vcomp
        ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y)) (c := (T.comp₁ g₂ f₂, y))
          (T.comp₂ β α, T.id₂ y) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁), γ))
        (B.hcomp (B.id₂ (T.comp₂ (T.comp₂ β α) (T.id₂ y)))
          ((T.comp z a c).mapHom2 (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y))
            ((T.comp a b c).mapIdHom (g₁, f₁), (T.hom z a).id₂ γ))) =
      B.vcomp
        ((T.comp z a c).mapHom2 (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, y))
          ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdHom (g₁, f₁)),
           (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ y) γ)))
        ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y)) (c := (T.comp₁ g₂ f₂, y))
          (T.comp₂ β α, T.id₂ y) (T.id₂ (T.comp₁ g₁ f₁), γ)) := by
    have h := (T.comp z a c).mapComp_natural
      (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y)) (c := (T.comp₁ g₂ f₂, y))
      (P.id₂ (a := (T.comp₁ g₁ f₁, y)) (b := (T.comp₁ g₂ f₂, y)) (T.comp₂ β α, T.id₂ y))
      (((T.comp a b c).mapIdHom (g₁, f₁), (T.hom z a).id₂ γ) :
        P.Hom2 (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y))
          (T.id₂ (T.comp₁ g₁ f₁), γ) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁), γ))
    dsimp only [P, Bicategory.prod] at h
    rw [(T.comp z a c).map_id₂, (T.hom z a).hcomp_id] at h
    exact h.symm
  have hNatR :
      B.vcomp
        ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₂ f₂, y))
          (T.comp₂ (T.id₂ g₂) (T.id₂ f₂), γ) (T.comp₂ β α, T.id₂ x))
        (B.hcomp
          ((T.comp z a c).mapHom2 (a := (T.comp₁ g₂ f₂, x)) (b := (T.comp₁ g₂ f₂, y))
            ((T.comp a b c).mapIdHom (g₂, f₂), (T.hom z a).id₂ γ))
          (B.id₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)))) =
      B.vcomp
        ((T.comp z a c).mapHom2 (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, y))
          ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)),
           (T.hom z a).id₂ ((T.hom z a).comp₁ γ (T.id₂ x))))
        ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₂ f₂, y))
          (T.id₂ (T.comp₁ g₂ f₂), γ) (T.comp₂ β α, T.id₂ x)) := by
    have h := (T.comp z a c).mapComp_natural
      (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₂ f₂, y))
      (((T.comp a b c).mapIdHom (g₂, f₂), (T.hom z a).id₂ γ) :
        P.Hom2 (a := (T.comp₁ g₂ f₂, x)) (b := (T.comp₁ g₂ f₂, y))
          (T.id₂ (T.comp₁ g₂ f₂), γ) (T.comp₂ (T.id₂ g₂) (T.id₂ f₂), γ))
      (P.id₂ (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (T.comp₂ β α, T.id₂ x))
    dsimp only [P, Bicategory.prod] at h
    rw [(T.comp z a c).map_id₂, (T.hom z a).hcomp_id] at h
    exact h.symm
  dsimp only [S, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.fixLeft,
    gpsBinSrcIsoHom, gpsCompL₂, psNatWhiskerL, fixLeft₂, pR2, pR1, pL2, pL1]
  erw [B.vcomp_assoc ((T.comp z a c).mapHom2 _), hNatL, ← B.vcomp_assoc, ← B.vcomp_assoc,
      ← (T.comp z a c).map_vcomp, ← (T.comp z a c).map_vcomp]
  erw [← B.vcomp_assoc (B.vcomp _ _), B.vcomp_assoc ((T.comp z a c).mapHom2 _), hNatR,
      B.vcomp_assoc ((T.comp z a c).mapHom2 _),
      B.vcomp_assoc ((T.comp z a c).mapHom2 _),
      ← B.vcomp_assoc ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₂ f₂, x)) (c := (T.comp₁ g₂ f₂, y))
        (T.id₂ (T.comp₁ g₂ f₂), γ) (T.comp₂ β α, T.id₂ x)),
      (T.comp z a c).mapComp_hom_inv, B.id_vcomp]
  erw [← B.vcomp_assoc ((T.comp z a c).mapHom2 _),
      ← B.vcomp_assoc (B.vcomp ((T.comp z a c).mapHom2 _) ((T.comp z a c).mapHom2 _)),
      ← (T.comp z a c).map_vcomp, ← (T.comp z a c).map_vcomp]
  apply congrArg (fun m => B.vcomp ((T.comp z a c).mapHom2 m)
    ((T.comp z a c).mapCompHom (a := (T.comp₁ g₁ f₁, x)) (b := (T.comp₁ g₁ f₁, y)) (c := (T.comp₁ g₂ f₂, y))
      (T.comp₂ β α, T.id₂ y) (T.id₂ (T.comp₁ g₁ f₁), γ)))
  apply Prod.ext
  · dsimp only [P, Bicategory.prod]
    erw [(T.hom a c).vcomp_assoc, (T.hom a c).vcomp_assoc]
    exact hFirst
  · dsimp only [P, Bicategory.prod]
    erw [(T.hom z a).vcomp_id, (T.hom z a).vcomp_id, (T.hom z a).vcomp_id, (T.hom z a).id_vcomp]

/-- Target-side comparison lemma for `yonedaCompNat_app_bicat`: relates `assocTgt` composition,
unitor naturality, and `gpsComp2Split` to `(gpsCompL₂ T z b c β).natHom` and `T.comp2NatL`. -/
private theorem yonedaCompNat_tgt_lem (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    {x y : T.Hom₁ z a} (γ : T.Hom₂ x y) :
    let B := T.hom z c
    let Q := (T.hom b c).prod ((T.hom a b).prod (T.hom z a))
    let R := (T.comp z b c).comp ((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b))
    let pR2 : Q.Hom (g₁, (f₁, y)) (g₂, (f₂, y)) := (β, (α, T.id₂ y))
    let pR1 : Q.Hom (g₁, (f₁, x)) (g₁, (f₁, y)) := (T.id₂ g₁, (T.id₂ f₁, γ))
    let pL2 : Q.Hom (g₂, (f₂, x)) (g₂, (f₂, y)) := (T.id₂ g₂, (T.id₂ f₂, γ))
    let pL1 : Q.Hom (g₁, (f₁, x)) (g₂, (f₂, x)) := (β, (α, T.id₂ x))
    let μ : Q.Hom2 (Q.comp₁ pR2 pR1) (Q.comp₁ pL2 pL1) :=
      ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
       ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv γ) ((T.hom z a).leftUnitorHom γ)))
    let v := T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ)
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b1' := T.comp₂ β (T.id₂ (T.comp₁ f₂ y))
    let b2' := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))
    let w2' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)
    let w1' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ)
    let φb1 : B.Hom2 (B.comp₁ b1' w1') (B.comp₁ v b1) :=
      (gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)
    let φb2 : B.Hom2 (B.comp₁ b2' w2') (B.comp₁ w1' b2) :=
      T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
        (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
        ((gpsCompL₂ T z a b α).natHom γ)
    B.vcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
      (B.vcomp (R.mapCompInv pL2 pL1)
        (B.vcomp (R.mapHom2 μ)
          (R.mapCompHom pR2 pR1))) =
    B.vcomp (B.assocHom v b1 b2)
      (B.vcomp (B.hcomp φb1 (B.id₂ b2))
        (B.vcomp (B.assocInv b1' w1' b2)
          (B.vcomp (B.hcomp (B.id₂ b1') φb2)
            (B.vcomp (B.assocHom b1' b2' w2')
              (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2')))))) := by
  let B := T.hom z c
  let P := (T.hom b c).prod (T.hom z b)
  let Q := (T.hom b c).prod ((T.hom a b).prod (T.hom z a))
  let R := (T.comp z b c).comp ((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b))
  let F := T.comp z b c
  let pR2 : Q.Hom (g₁, (f₁, y)) (g₂, (f₂, y)) := (β, (α, T.id₂ y))
  let pR1 : Q.Hom (g₁, (f₁, x)) (g₁, (f₁, y)) := (T.id₂ g₁, (T.id₂ f₁, γ))
  let pL2 : Q.Hom (g₂, (f₂, x)) (g₂, (f₂, y)) := (T.id₂ g₂, (T.id₂ f₂, γ))
  let pL1 : Q.Hom (g₁, (f₁, x)) (g₂, (f₂, x)) := (β, (α, T.id₂ x))
  let μ : Q.Hom2 (Q.comp₁ pR2 pR1) (Q.comp₁ pL2 pL1) :=
    ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
     ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
      (T.hom z a).vcomp ((T.hom z a).rightUnitorInv γ) ((T.hom z a).leftUnitorHom γ)))
  let v := T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ)
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b1' := T.comp₂ β (T.id₂ (T.comp₁ f₂ y))
  let b2' := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))
  let w2' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)
  let w1' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ)
  let h3L := B.vcomp
    (F.mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
      (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ)
      (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
        (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x))))
    (B.hcomp (B.id₂ v)
      (F.mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
        (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x))))
  suffices hMain :
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
          (B.vcomp (R.mapCompInv pL2 pL1)
            (B.vcomp (R.mapHom2 μ)
              (R.mapCompHom pR2 pR1)))) =
      B.vcomp h3L
        (B.vcomp (B.assocHom v b1 b2)
          (B.vcomp (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ b2))
            (B.vcomp (B.assocInv b1' w1' b2)
              (B.vcomp (B.hcomp (B.id₂ b1')
                (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                  (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
                  ((gpsCompL₂ T z a b α).natHom γ)))
                (B.vcomp (B.assocHom b1' b2' w2')
                  (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2'))))))) by
    let h3LInv := B.vcomp
      (B.hcomp (B.id₂ v)
        (F.mapCompInv (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
          (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x))))
      (F.mapCompInv (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
        (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ)
        (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
          (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x))))
    have hInv : B.vcomp h3LInv h3L = B.id₂ _ := by
      dsimp only [h3LInv, h3L]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (F.mapCompInv _ _), F.mapComp_inv_hom, B.id_vcomp,
          B.interchange, B.id_vcomp, F.mapComp_inv_hom, B.hcomp_id]
    have h1 := congrArg (fun m => B.vcomp h3LInv m) hMain
    rw [← B.vcomp_assoc h3LInv h3L, ← B.vcomp_assoc h3LInv h3L, hInv, B.id_vcomp, B.id_vcomp] at h1
    exact h1
  let targetM : P.Hom2 (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ y))
      (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₁ y)) (c := (g₂, T.comp₁ f₂ y))
        (β, T.comp₂ α (T.id₂ y)) (T.id₂ g₁, T.comp₂ (T.id₂ f₁) γ))
      (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
        (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ)
        (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
          (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x)))) :=
    ((T.hom b c).vcomp
       ((T.hom b c).hcomp ((T.hom b c).id₂ (T.id₂ g₂)) ((T.hom b c).rightUnitorInv β))
       ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β)),
     (T.hom z b).vcomp
       ((T.hom z b).hcomp ((T.hom z b).id₂ (T.comp₂ (T.id₂ f₂) γ)) ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))))
       ((gpsCompL₂ T z a b α).natHom γ))
  have hLHS :
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
          (B.vcomp (R.mapCompInv pL2 pL1)
            (B.vcomp (R.mapHom2 μ)
              (R.mapCompHom pR2 pR1)))) =
      B.vcomp (F.mapHom2 targetM)
        (F.mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₁ y)) (c := (g₂, T.comp₁ f₂ y))
          (β, T.comp₂ α (T.id₂ y)) (T.id₂ g₁, T.comp₂ (T.id₂ f₁) γ)) := by
    dsimp only [h3L, gpsComp2Split, R, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, F, μ, pR2, pR1, pL2, pL1]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ v) ((T.comp z b c).mapCompHom _ _)), B.interchange,
        B.id_vcomp]
    have hCancel : B.vcomp ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
        (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x)))
      ((T.hom z c).vcomp ((T.comp z b c).mapCompInv (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
        (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x)))
        (T.comp₃ ((T.hom b c).rightUnitorInv β) ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))))) =
      T.comp₃ ((T.hom b c).rightUnitorInv β) ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))) := by
      change (T.hom z c).vcomp _ _ = _
      rw [← (T.hom z c).vcomp_assoc, (T.comp z b c).mapComp_hom_inv, (T.hom z c).id_vcomp]
    rw [hCancel]
    have hNat1 := (T.comp z b c).mapComp_natural
      (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
      (P.id₂ (a := (g₂, T.comp₁ f₂ x)) (b := (g₂, T.comp₁ f₂ y)) (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ))
      (((T.hom b c).rightUnitorInv β, (T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))) :
        P.Hom2 (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x))
          (β, T.comp₂ α (T.id₂ x))
          (P.comp₁ (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ x))
            (β, T.id₂ (T.comp₁ f₂ x)) (T.id₂ g₁, T.comp₂ α (T.id₂ x))))
    dsimp only [P, Bicategory.prod] at hNat1
    rw [(T.comp z b c).map_id₂] at hNat1
    dsimp only [B]
    erw [← (T.hom z c).vcomp_assoc ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
          (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ) _),
        ← hNat1]
    simp only [(T.hom z c).vcomp_assoc]
    erw [← (T.hom z c).vcomp_assoc ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₂, T.comp₁ f₂ x)) (c := (g₂, T.comp₁ f₂ y))
          (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ) (β, T.comp₂ α (T.id₂ x))),
        (T.comp z b c).mapComp_hom_inv, (T.hom z c).id_vcomp]
    simp only [← (T.hom z c).vcomp_assoc]
    rw [← (T.comp z b c).map_vcomp, ← (T.comp z b c).map_vcomp, ← (T.comp z b c).map_vcomp]
    apply congrArg (fun m => (T.hom z c).vcomp ((T.comp z b c).mapHom2 m)
      ((T.comp z b c).mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₁ y)) (c := (g₂, T.comp₁ f₂ y))
        (β, T.comp₂ α (T.id₂ y)) (T.id₂ g₁, T.comp₂ (T.id₂ f₁) γ)))
    apply Prod.ext
    · dsimp only [P, Bicategory.prod, targetM]
      rw [(T.hom b c).vcomp_id, (T.hom b c).vcomp_id]
    · dsimp only [P, Bicategory.prod, targetM]
      rw [(T.hom z b).vcomp_assoc, (T.hom z b).vcomp_assoc]
      rfl
  have hRHS :
      B.vcomp h3L
        (B.vcomp (B.assocHom v b1 b2)
          (B.vcomp (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ b2))
            (B.vcomp (B.assocInv b1' w1' b2)
              (B.vcomp (B.hcomp (B.id₂ b1')
                (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                  (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
                  ((gpsCompL₂ T z a b α).natHom γ)))
                (B.vcomp (B.assocHom b1' b2' w2')
                  (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2'))))))) =
      B.vcomp (F.mapHom2 targetM)
        (F.mapCompHom (a := (g₁, T.comp₁ f₁ x)) (b := (g₁, T.comp₁ f₁ y)) (c := (g₂, T.comp₁ f₂ y))
          (β, T.comp₂ α (T.id₂ y)) (T.id₂ g₁, T.comp₂ (T.id₂ f₁) γ)) := by
    let e1 : P.Hom (g₂, T.comp₁ f₂ x) (g₂, T.comp₁ f₂ y) := (T.id₂ g₂, T.comp₂ (T.id₂ f₂) γ)
    let e2 : P.Hom (g₁, T.comp₁ f₂ x) (g₂, T.comp₁ f₂ x) := (β, T.id₂ (T.comp₁ f₂ x))
    let e3 : P.Hom (g₁, T.comp₁ f₁ x) (g₁, T.comp₁ f₂ x) := (T.id₂ g₁, T.comp₂ α (T.id₂ x))
    let d1 : P.Hom (g₁, T.comp₁ f₂ y) (g₂, T.comp₁ f₂ y) := (β, T.id₂ (T.comp₁ f₂ y))
    let d2 : P.Hom (g₁, T.comp₁ f₂ x) (g₁, T.comp₁ f₂ y) := (T.id₂ g₁, T.comp₂ (T.id₂ f₂) γ)
    let d3 : P.Hom (g₁, T.comp₁ f₁ y) (g₁, T.comp₁ f₂ y) := (T.id₂ g₁, T.comp₂ α (T.id₂ y))
    let d4 : P.Hom (g₁, T.comp₁ f₁ x) (g₁, T.comp₁ f₁ y) := (T.id₂ g₁, T.comp₂ (T.id₂ f₁) γ)
    have hAssoc1 :
        B.vcomp h3L (B.assocHom v b1 b2) =
        B.vcomp (F.mapHom2 (P.assocHom e1 e2 e3))
          (B.vcomp (F.mapCompHom (P.comp₁ e1 e2) e3)
            (B.hcomp (F.mapCompHom e1 e2) (B.id₂ b2))) := by
      dsimp only [h3L]
      rw [B.vcomp_assoc]
      exact (F.map_assoc e1 e2 e3).symm
    have hAssoc2 :
        B.vcomp (F.mapCompHom (P.comp₁ d1 d2) e3)
          (B.vcomp (B.hcomp (F.mapCompHom d1 d2) (B.id₂ b2)) (B.assocInv b1' w1' b2)) =
        B.vcomp (F.mapHom2 (P.assocInv d1 d2 e3))
          (B.vcomp (F.mapCompHom d1 (P.comp₁ d2 e3))
            (B.hcomp (B.id₂ b1') (F.mapCompHom d2 e3))) := by
      have hA := F.map_assoc d1 d2 e3
      have h1 := congrArg (fun m => B.vcomp (F.mapHom2 (P.assocInv d1 d2 e3)) (B.vcomp m (B.assocInv b1' w1' b2))) hA
      dsimp only [B] at h1
      simp only [(T.hom z c).vcomp_assoc] at h1
      erw [← (T.hom z c).vcomp_assoc (F.mapHom2 (P.assocInv d1 d2 e3)), ← F.map_vcomp, P.assoc_inv_hom, F.map_id₂, (T.hom z c).id_vcomp] at h1
      erw [(T.hom z c).assoc_hom_inv, (T.hom z c).vcomp_id] at h1
      exact h1
    have hAssoc3 :
        B.vcomp (F.mapCompHom d1 (P.comp₁ d3 d4))
          (B.vcomp (B.hcomp (B.id₂ b1') (F.mapCompHom d3 d4)) (B.assocHom b1' b2' w2')) =
        B.vcomp (F.mapHom2 (P.assocHom d1 d3 d4))
          (B.vcomp (F.mapCompHom (P.comp₁ d1 d3) d4)
            (B.hcomp (F.mapCompHom d1 d3) (B.id₂ w2'))) :=
      (F.map_assoc d1 d3 d4).symm
    rw [← B.vcomp_assoc h3L, hAssoc1]
    simp only [B.vcomp_assoc]
    let m1 : P.Hom2 (P.comp₁ d1 d2) (P.comp₁ e1 e2) :=
      ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
       (T.hom z b).vcomp ((T.hom z b).rightUnitorInv (T.comp₂ (T.id₂ f₂) γ))
         ((T.hom z b).leftUnitorHom (T.comp₂ (T.id₂ f₂) γ)))
    have hStep1 :
        B.vcomp (B.hcomp (F.mapCompHom e1 e2) (B.id₂ b2))
          (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ b2)) =
        B.vcomp (B.hcomp (F.mapHom2 m1) (B.id₂ b2))
          (B.hcomp (F.mapCompHom d1 d2) (B.id₂ b2)) := by
      erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun u => B.hcomp u (B.id₂ b2))
      dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, Pseudofunctor.fixLeft, F, m1, e1, e2, d1, d2, B]
      erw [← (T.hom z c).vcomp_assoc, ← (T.hom z c).vcomp_assoc, (T.comp z b c).mapComp_hom_inv, (T.hom z c).id_vcomp]
      rfl
    rw [← B.vcomp_assoc (B.hcomp (F.mapCompHom e1 e2) (B.id₂ b2)), hStep1]
    erw [B.vcomp_assoc (B.hcomp (F.mapHom2 m1) (B.id₂ b2))]
    have hNatA := (F.mapComp_natural m1 (P.id₂ e3)).symm
    rw [F.map_id₂] at hNatA
    erw [← B.vcomp_assoc (F.mapCompHom (P.comp₁ e1 e2) e3), hNatA, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (F.mapCompHom d1 d2) (B.id₂ b2)),
        ← B.vcomp_assoc (F.mapCompHom (P.comp₁ d1 d2) e3), hAssoc2]
    simp only [B.vcomp_assoc]
    let m2 : P.Hom2 (P.comp₁ d3 d4) (P.comp₁ d2 e3) :=
      ((T.hom b c).vcomp ((T.hom b c).rightUnitorInv (T.id₂ g₁)) ((T.hom b c).leftUnitorHom (T.id₂ g₁)),
       (gpsCompL₂ T z a b α).natHom γ)
    have hStep2 :
        B.vcomp (B.hcomp (B.id₂ b1') (F.mapCompHom d2 e3))
          (B.hcomp (B.id₂ b1')
            (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
              (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
              ((gpsCompL₂ T z a b α).natHom γ))) =
        B.vcomp (B.hcomp (B.id₂ b1') (F.mapHom2 m2))
          (B.hcomp (B.id₂ b1') (F.mapCompHom d3 d4)) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun u => B.hcomp (B.id₂ b1') u)
      dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, F, m2]
      rw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z b c).mapComp_hom_inv, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ b1') (F.mapCompHom d2 e3)), hStep2, B.vcomp_assoc]
    have hNatB := (F.mapComp_natural (P.id₂ d1) m2).symm
    rw [F.map_id₂] at hNatB
    rw [← B.vcomp_assoc (F.mapCompHom d1 (P.comp₁ d2 e3)), hNatB, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ b1') (F.mapCompHom d3 d4)),
        ← B.vcomp_assoc (F.mapCompHom d1 (P.comp₁ d3 d4)), hAssoc3]
    simp only [B.vcomp_assoc]
    let m3 : P.Hom2 (β, T.comp₂ α (T.id₂ y)) (P.comp₁ d1 d3) :=
      ((T.hom b c).rightUnitorInv β, (T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ y)))
    have hStep3 :
        B.vcomp (B.hcomp (F.mapCompHom d1 d3) (B.id₂ w2'))
          (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2')) =
        B.hcomp (F.mapHom2 m3) (B.id₂ w2') := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (fun u => B.hcomp u (B.id₂ w2'))
      dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, m3]
      rw [← B.vcomp_assoc, (T.comp z b c).mapComp_hom_inv, B.id_vcomp]
    rw [hStep3]
    have hNatC := (F.mapComp_natural m3 (P.id₂ d4)).symm
    rw [F.map_id₂] at hNatC
    erw [hNatC]
    dsimp only [B]
    simp only [← (T.hom z c).vcomp_assoc, ← F.map_vcomp]
    refine congrArg (fun m => (T.hom z c).vcomp (F.mapHom2 m) _) ?_
    apply Prod.ext
    · let C := T.hom b c
      dsimp only [P, Bicategory.prod, m1, m2, m3, e1, e2, e3, d1, d2, d3, d4]
      have hMid : C.vcomp (C.rightUnitorInv (C.id₁ g₁)) (C.leftUnitorHom (C.id₁ g₁)) = C.id₂ (C.comp₁ (C.id₁ g₁) (C.id₁ g₁)) := by
        rw [C.leftUnitor_id_eq_rightUnitor_id, C.rightUnitor_inv_hom]
      rw [hMid, C.hcomp_id, C.id_vcomp]
      have hCancel :
          C.vcomp (C.assocInv β (C.id₁ g₁) (C.id₁ g₁))
            (C.vcomp (C.assocHom β (C.id₁ g₁) (C.id₁ g₁)) (C.hcomp (C.rightUnitorInv β) (C.id₂ (C.id₁ g₁)))) =
          C.hcomp (C.rightUnitorInv β) (C.id₂ (C.id₁ g₁)) := by
        rw [← C.vcomp_assoc, C.assoc_inv_hom, C.id_vcomp]
      rw [hCancel, C.interchange, C.id_vcomp, C.vcomp_assoc, C.rightUnitor_hom_inv, C.vcomp_id]
      have hL1 : C.vcomp (C.assocHom (C.id₁ g₂) β (C.id₁ g₁))
          (C.hcomp (C.leftUnitorInv β) (C.id₂ (C.id₁ g₁))) =
          C.leftUnitorInv (C.comp₁ β (C.id₁ g₁)) := by
        have h := (C.leftUnitor_comp β (C.id₁ g₁)).symm
        have hA := congrArg (fun w => C.vcomp (C.assocHom (C.id₁ g₂) β (C.id₁ g₁))
          (C.vcomp (C.hcomp (C.leftUnitorInv β) (C.id₂ (C.id₁ g₁))) (C.vcomp w (C.leftUnitorInv (C.comp₁ β (C.id₁ g₁)))))) h
        simp only [C.vcomp_assoc] at hA
        rw [← C.vcomp_assoc (C.hcomp (C.leftUnitorInv β) (C.id₂ (C.id₁ g₁))), C.interchange,
            C.id_vcomp, C.leftUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
            ← C.vcomp_assoc (C.assocHom _ _ _), C.assoc_hom_inv, C.id_vcomp,
            C.leftUnitor_hom_inv, C.vcomp_id] at hA
        exact hA.symm
      rw [hL1]
      have hNat := C.leftUnitor_natural (C.rightUnitorInv β)
      have hL2 := congrArg (fun w => C.vcomp (C.leftUnitorInv (C.comp₁ β (C.id₁ g₁)))
        (C.vcomp w (C.leftUnitorInv β))) hNat
      simp only [C.vcomp_assoc] at hL2
      rw [C.leftUnitor_hom_inv, C.vcomp_id,
          ← C.vcomp_assoc (C.leftUnitorInv (C.comp₁ β (C.id₁ g₁))), C.leftUnitor_inv_hom, C.id_vcomp] at hL2
      dsimp only [targetM]
      rw [← C.vcomp_assoc, ← hL2, C.vcomp_assoc, C.rightUnitor_inv_hom, C.vcomp_id]
    · let D := T.hom z b
      let u := T.comp₂ (T.id₂ f₂) γ
      let s := T.comp₂ α (T.id₂ x)
      let s' := T.comp₂ α (T.id₂ y)
      let t := T.comp₂ (T.id₂ f₁) γ
      let η : D.Hom2 (D.comp₁ s' t) (D.comp₁ u s) := (gpsCompL₂ T z a b α).natHom γ
      dsimp only [P, Bicategory.prod, m1, m2, m3, e1, e2, e3, d1, d2, d3, d4]
      have h1 : D.vcomp (D.assocHom u (D.id₁ (T.comp₁ f₂ x)) s)
          (D.hcomp (D.vcomp (D.rightUnitorInv u) (D.leftUnitorHom u)) (D.id₂ s)) =
          D.vcomp (D.hcomp (D.id₂ u) (D.leftUnitorInv s))
            (D.hcomp (D.leftUnitorHom u) (D.id₂ s)) := by
        have hT := D.triangle u s
        have hA := congrArg (fun w => D.vcomp (D.hcomp (D.id₂ u) (D.leftUnitorInv s))
          (D.vcomp w (D.hcomp (D.rightUnitorInv u) (D.id₂ s)))) hT
        simp only [D.vcomp_assoc] at hA
        rw [← D.vcomp_assoc (D.hcomp (D.id₂ u) (D.leftUnitorInv s)), D.interchange,
            D.id_vcomp, D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp] at hA
        rw [D.interchange, D.id_vcomp, D.rightUnitor_hom_inv, D.hcomp_id, D.vcomp_id] at hA
        have hSplit : D.hcomp (D.vcomp (D.rightUnitorInv u) (D.leftUnitorHom u)) (D.id₂ s) =
            D.vcomp (D.hcomp (D.rightUnitorInv u) (D.id₂ s)) (D.hcomp (D.leftUnitorHom u) (D.id₂ s)) := by
          rw [D.interchange, D.id_vcomp]
        rw [hSplit, ← D.vcomp_assoc, hA]
      have h2 : D.vcomp (D.hcomp (D.leftUnitorHom u) (D.id₂ s)) (D.assocInv (D.id₁ (T.comp₁ f₂ y)) u s) =
          D.leftUnitorHom (D.comp₁ u s) := (D.leftUnitor_comp u s).symm
      have h3 : D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ y)) s' t)
          (D.hcomp (D.leftUnitorInv s') (D.id₂ t)) =
          D.leftUnitorInv (D.comp₁ s' t) := by
        have h := (D.leftUnitor_comp s' t).symm
        have hA := congrArg (fun w => D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ y)) s' t)
          (D.vcomp (D.hcomp (D.leftUnitorInv s') (D.id₂ t)) (D.vcomp w (D.leftUnitorInv (D.comp₁ s' t))))) h
        simp only [D.vcomp_assoc] at hA
        rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv s') (D.id₂ t)), D.interchange,
            D.id_vcomp, D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
            ← D.vcomp_assoc (D.assocHom _ _ _), D.assoc_hom_inv, D.id_vcomp,
            D.leftUnitor_hom_inv, D.vcomp_id] at hA
        exact hA.symm
      rw [← D.vcomp_assoc (D.assocHom u _ s), h1, D.vcomp_assoc,
          ← D.vcomp_assoc (D.hcomp (D.leftUnitorHom u) (D.id₂ s)), h2,
          h3, ← D.vcomp_assoc (D.leftUnitorHom (D.comp₁ u s)),
          ← D.leftUnitor_natural η, D.vcomp_assoc, D.leftUnitor_hom_inv, D.vcomp_id]
  rw [hLHS, hRHS]

/-- Pointwise bicategory naturality equation for `yonedaCompNatBicat` along `γ : T.Hom₂ x y`. -/
private theorem yonedaCompNat_app_bicat (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    {x y : T.Hom₁ z a} (γ : T.Hom₂ x y) :
    let B := T.hom z c
    let a1 := T.assoc₂ g₂ f₂ x
    let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ x)
    let a1' := T.assoc₂ g₂ f₂ y
    let a2' := T.comp₂ (T.comp₂ β α) (T.id₂ y)
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b3 := T.assoc₂ g₁ f₁ x
    let b1' := T.comp₂ β (T.id₂ (T.comp₁ f₂ y))
    let b2' := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))
    let b3' := T.assoc₂ g₁ f₁ y
    let u := T.comp₂ (T.id₂ (T.comp₁ g₁ f₁)) γ
    let v := T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ)
    let u2 := T.comp₂ (T.id₂ (T.comp₁ g₂ f₂)) γ
    let w2' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)
    let w1' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ)
    let φa : B.Hom2 (B.comp₁ a2' u) (B.comp₁ u2 a2) :=
      (gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ
    let ψa : B.Hom2 (B.comp₁ a1' u2) (B.comp₁ v a1) :=
      (gpsBinAssocPsNat T z g₂ f₂).natHom γ
    let φb3 : B.Hom2 (B.comp₁ b3' u) (B.comp₁ w2' b3) :=
      (gpsBinAssocPsNat T z g₁ f₁).natHom γ
    let φb2 : B.Hom2 (B.comp₁ b2' w2') (B.comp₁ w1' b2) :=
      T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
        (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
        ((gpsCompL₂ T z a b α).natHom γ)
    let φb1 : B.Hom2 (B.comp₁ b1' w1') (B.comp₁ v b1) :=
      (gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)
    B.vcomp (B.hcomp (B.id₂ v) (yonedaCompNatBicat T z β α x))
      (B.vcomp (B.assocHom v a1 a2)
        (B.vcomp (B.hcomp ψa (B.id₂ a2))
          (B.vcomp (B.assocInv a1' u2 a2)
            (B.hcomp (B.id₂ a1') φa)))) =
    B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3))
      (B.vcomp (B.hcomp φb1 (B.id₂ (B.comp₁ b2 b3)))
        (B.vcomp (B.assocInv b1' w1' (B.comp₁ b2 b3))
          (B.vcomp (B.hcomp (B.id₂ b1')
              (B.vcomp (B.assocHom w1' b2 b3)
                (B.vcomp (B.hcomp φb2 (B.id₂ b3)) (B.assocInv b2' w2' b3))))
            (B.vcomp (B.hcomp (B.id₂ b1') (B.hcomp (B.id₂ b2') φb3))
              (B.vcomp (B.hcomp (B.id₂ b1') (B.assocHom b2' b3' u))
                (B.vcomp (B.assocHom b1' (B.comp₁ b2' b3') u)
                  (B.vcomp (B.hcomp (yonedaCompNatBicat T z β α y) (B.id₂ u))
                    (B.assocInv a1' a2' u)))))))) := by
  let B := T.hom z c
  let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z a)
  let A := (T.assoc z a b c).toFun
  let S := (T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))
  let R := (T.comp z b c).comp (((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b)).comp
    (Pseudofunctor.prodAssoc (T.hom b c) (T.hom a b) (T.hom z a)))
  let pR2 : Q.Hom ((g₁, f₁), y) ((g₂, f₂), y) := ((β, α), T.id₂ y)
  let pR1 : Q.Hom ((g₁, f₁), x) ((g₁, f₁), y) := ((T.id₂ g₁, T.id₂ f₁), γ)
  let pL2 : Q.Hom ((g₂, f₂), x) ((g₂, f₂), y) := ((T.id₂ g₂, T.id₂ f₂), γ)
  let pL1 : Q.Hom ((g₁, f₁), x) ((g₂, f₂), x) := ((β, α), T.id₂ x)
  let μ : Q.Hom2 (Q.comp₁ pR2 pR1) (Q.comp₁ pL2 pL1) :=
    (((T.hom b c).vcomp ((T.hom b c).leftUnitorInv β) ((T.hom b c).rightUnitorHom β),
      (T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α)),
     (T.hom z a).vcomp ((T.hom z a).rightUnitorInv γ) ((T.hom z a).leftUnitorHom γ))
  let a1 := T.assoc₂ g₂ f₂ x
  let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ x)
  let a1' := T.assoc₂ g₂ f₂ y
  let a2' := T.comp₂ (T.comp₂ β α) (T.id₂ y)
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3 := T.assoc₂ g₁ f₁ x
  let b1' := T.comp₂ β (T.id₂ (T.comp₁ f₂ y))
  let b2' := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))
  let b3' := T.assoc₂ g₁ f₁ y
  let u := T.comp₂ (T.id₂ (T.comp₁ g₁ f₁)) γ
  let v := T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ)
  let u2 := T.comp₂ (T.id₂ (T.comp₁ g₂ f₂)) γ
  let w2' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)
  let w1' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ)
  -- Core pseudonaturality equation for `A` along `μ : pR2 • pR1 ⇛ pL2 • pL1`
  have hNatA := A.nat_naturality μ
  have hCompL := A.nat_comp pL2 pL1
  have hCompR := A.nat_comp pR2 pR1
  have hCore :
      B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
        (B.vcomp (B.hcomp (R.mapHom2 μ) (B.id₂ b3))
          (B.vcomp (B.hcomp (R.mapCompHom pR2 pR1) (B.id₂ b3))
            (B.vcomp (B.assocInv (R.mapHom pR2) w2' b3)
              (B.vcomp (B.hcomp (B.id₂ (R.mapHom pR2)) (A.natHom pR1))
                (B.vcomp (B.assocHom (R.mapHom pR2) b3' (S.mapHom pR1))
                  (B.vcomp (B.hcomp (A.natHom pR2) (B.id₂ (S.mapHom pR1)))
                    (B.assocInv a1' a2' (S.mapHom pR1)))))))) =
      B.vcomp (B.assocInv v (R.mapHom pL1) b3)
        (B.vcomp (B.hcomp (B.id₂ v) (A.natHom pL1))
          (B.vcomp (B.assocHom v a1 a2)
            (B.vcomp (B.hcomp (A.natHom pL2) (B.id₂ a2))
              (B.vcomp (B.assocInv a1' (S.mapHom pL2) a2)
                (B.vcomp (B.hcomp (B.id₂ a1') (S.mapCompInv pL2 pL1))
                  (B.vcomp (B.hcomp (B.id₂ a1') (S.mapHom2 μ))
                    (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1)))))))) := by
    -- Derive `hCore` directly from `hNatA`, `hCompL`, `hCompR`
    have hL1 := congrArg (fun m => B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3)) m) hCompL
    erw [← B.vcomp_assoc (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3)),
        ← B.vcomp_assoc (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3)),
        B.interchange, B.id_vcomp, R.mapComp_inv_hom, B.hcomp_id, B.id_vcomp] at hL1
    have hL2 := congrArg (fun m => B.vcomp m (B.hcomp (B.id₂ a1') (S.mapCompInv pL2 pL1))) hL1
    erw [B.vcomp_assoc (B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3)) (A.natHom (Q.comp₁ pL2 pL1))),
        B.interchange, B.id_vcomp, S.mapComp_hom_inv, B.hcomp_id, B.vcomp_id] at hL2
    calc _ = B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
              (B.vcomp (B.hcomp (R.mapHom2 μ) (B.id₂ b3))
                (B.vcomp (A.natHom (Q.comp₁ pR2 pR1)) (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1)))) := by
              erw [hCompR]
         _ = B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
              (B.vcomp (A.natHom (Q.comp₁ pL2 pL1))
                (B.vcomp (B.hcomp (B.id₂ a1') (S.mapHom2 μ)) (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1)))) := by
              erw [← B.vcomp_assoc (B.hcomp (R.mapHom2 μ) (B.id₂ b3)), hNatA, B.vcomp_assoc]
         _ = B.vcomp (B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3)) (A.natHom (Q.comp₁ pL2 pL1)))
              (B.vcomp (B.hcomp (B.id₂ a1') (S.mapHom2 μ)) (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1))) := by
              rw [← B.vcomp_assoc]
         _ = _ := by
              erw [hL2]; dsimp only [B]; simp only [(T.hom z c).vcomp_assoc]; rfl
  -- Now compose `hCore` on the right with `B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ))`
  -- and on the left with `B.assocHom v b1 (B.comp₁ b2 b3) ∘ ...` via `yonedaCompNat_src_lem` & `yonedaCompNat_tgt_lem`!
  have hSrc := yonedaCompNat_src_lem T z β α γ
  have hTgt := yonedaCompNat_tgt_lem T z β α γ
  have hCore1 := congrArg (fun m =>
    B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3))
      (B.vcomp (B.assocInv v b1 (B.comp₁ b2 b3))
        (B.vcomp (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3))
          (B.vcomp (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3)))
            (B.vcomp (B.assocHom v (R.mapHom pL1) b3)
              (B.vcomp m (B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ))))))))) hCore
  -- Simplify RHS of `hCore1` to LHS of our goal!
  have hGoalLHS :
      B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3))
        (B.vcomp (B.assocInv v b1 (B.comp₁ b2 b3))
          (B.vcomp (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3))
            (B.vcomp (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3)))
              (B.vcomp (B.assocHom v (R.mapHom pL1) b3)
                (B.vcomp
                  (B.vcomp (B.assocInv v (R.mapHom pL1) b3)
                    (B.vcomp (B.hcomp (B.id₂ v) (A.natHom pL1))
                      (B.vcomp (B.assocHom v a1 a2)
                        (B.vcomp (B.hcomp (A.natHom pL2) (B.id₂ a2))
                          (B.vcomp (B.assocInv a1' (S.mapHom pL2) a2)
                            (B.vcomp (B.hcomp (B.id₂ a1') (S.mapCompInv pL2 pL1))
                              (B.vcomp (B.hcomp (B.id₂ a1') (S.mapHom2 μ))
                                (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1)))))))))
                  (B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ)))))))) =
      B.vcomp (B.hcomp (B.id₂ v) (yonedaCompNatBicat T z β α x))
        (B.vcomp (B.assocHom v a1 a2)
          (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z g₂ f₂).natHom γ) (B.id₂ a2))
            (B.vcomp (B.assocInv a1' u2 a2)
              (B.hcomp (B.id₂ a1') ((gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ))))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom v b1 (B.comp₁ b2 b3)), B.assoc_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom v (R.mapHom pL1) b3), B.assoc_hom_inv, B.id_vcomp]
    -- Combine `hSrc` on the tail
    have hTail :
        B.vcomp (B.hcomp (B.id₂ a1') (S.mapCompInv pL2 pL1))
          (B.vcomp (B.hcomp (B.id₂ a1') (S.mapHom2 μ))
            (B.vcomp (B.hcomp (B.id₂ a1') (S.mapCompHom pR2 pR1))
              (B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ))))) =
        B.vcomp (B.hcomp (B.id₂ a1') (B.hcomp (gpsBinSrcIsoHom T z g₂ f₂ γ) (B.id₂ a2)))
          (B.hcomp (B.id₂ a1') ((gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ)) := by
      erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
          hSrc, ← B.vcomp_assoc (S.mapCompInv pL2 pL1), S.mapComp_inv_hom, B.id_vcomp,
          B.interchange, B.id_vcomp]; rfl
    rw [hTail]
    -- Push `gpsBinSrcIsoHom T z g₂ f₂ γ` across `assocInv a1' _ a2` into `ψa`
    have hPush :
        B.vcomp (B.assocInv a1' (S.mapHom pL2) a2)
          (B.hcomp (B.id₂ a1') (B.hcomp (gpsBinSrcIsoHom T z g₂ f₂ γ) (B.id₂ a2))) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ a1') (gpsBinSrcIsoHom T z g₂ f₂ γ)) (B.id₂ a2))
          (B.assocInv a1' u2 a2) :=
      (B.assocInv_natural (B.id₂ a1') (gpsBinSrcIsoHom T z g₂ f₂ γ) (B.id₂ a2)).symm
    erw [← B.vcomp_assoc (B.assocInv a1' (S.mapHom pL2) a2), hPush, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (A.natHom pL2) (B.id₂ a2)), B.interchange, B.id_vcomp]
    -- Combine the 3 `B.hcomp (B.id₂ v)` terms into `yonedaCompNatBicat`
    erw [← B.vcomp_assoc (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3))),
        B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3)),
        B.interchange, B.id_vcomp]
    rfl
  -- Simplify LHS of `hCore1` to RHS of our goal!
  have hGoalRHS :
      B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3))
        (B.vcomp (B.assocInv v b1 (B.comp₁ b2 b3))
          (B.vcomp (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3))
            (B.vcomp (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3)))
              (B.vcomp (B.assocHom v (R.mapHom pL1) b3)
                (B.vcomp
                  (B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
                    (B.vcomp (B.hcomp (R.mapHom2 μ) (B.id₂ b3))
                      (B.vcomp (B.hcomp (R.mapCompHom pR2 pR1) (B.id₂ b3))
                        (B.vcomp (B.assocInv (R.mapHom pR2) w2' b3)
                          (B.vcomp (B.hcomp (B.id₂ (R.mapHom pR2)) (A.natHom pR1))
                            (B.vcomp (B.assocHom (R.mapHom pR2) b3' (S.mapHom pR1))
                              (B.vcomp (B.hcomp (A.natHom pR2) (B.id₂ (S.mapHom pR1)))
                                (B.assocInv a1' a2' (S.mapHom pR1)))))))))
                  (B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ)))))))) =
      B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3))
        (B.vcomp (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ (B.comp₁ b2 b3)))
          (B.vcomp (B.assocInv b1' w1' (B.comp₁ b2 b3))
            (B.vcomp (B.hcomp (B.id₂ b1')
                (B.vcomp (B.assocHom w1' b2 b3)
                  (B.vcomp (B.hcomp (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                    (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
                    ((gpsCompL₂ T z a b α).natHom γ)) (B.id₂ b3)) (B.assocInv b2' w2' b3))))
              (B.vcomp (B.hcomp (B.id₂ b1') (B.hcomp (B.id₂ b2') ((gpsBinAssocPsNat T z g₁ f₁).natHom γ)))
                (B.vcomp (B.hcomp (B.id₂ b1') (B.assocHom b2' b3' u))
                  (B.vcomp (B.assocHom b1' (B.comp₁ b2' b3') u)
                    (B.vcomp (B.hcomp (yonedaCompNatBicat T z β α y) (B.id₂ u))
                      (B.assocInv a1' a2' u)))))))) := by
    simp only [B.vcomp_assoc]
    -- Push `gpsBinSrcIsoHom T z g₁ f₁ γ` past `assocInv a1' a2'`, `A.natHom pR2`, `assocHom` into `φb3`
    have hPush1 :
        B.vcomp (B.assocInv a1' a2' (S.mapHom pR1))
          (B.hcomp (B.id₂ a1') (B.hcomp (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ))) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ a1' a2')) (gpsBinSrcIsoHom T z g₁ f₁ γ))
          (B.assocInv a1' a2' u) := by
      have h := (B.assocInv_natural (B.id₂ a1') (B.id₂ a2') (gpsBinSrcIsoHom T z g₁ f₁ γ)).symm
      rw [B.hcomp_id] at h; exact h
    rw [hPush1]
    have hSwap1 :
        B.vcomp (B.hcomp (A.natHom pR2) (B.id₂ (S.mapHom pR1)))
          (B.hcomp (B.id₂ (B.comp₁ a1' a2')) (gpsBinSrcIsoHom T z g₁ f₁ γ)) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ (R.mapHom pR2) b3')) (gpsBinSrcIsoHom T z g₁ f₁ γ))
          (B.hcomp (A.natHom pR2) (B.id₂ u)) := by
      erw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]; rfl
    erw [← B.vcomp_assoc (B.hcomp (A.natHom pR2) (B.id₂ (S.mapHom pR1))), hSwap1, B.vcomp_assoc]
    have hPush2 :
        B.vcomp (B.assocHom (R.mapHom pR2) b3' (S.mapHom pR1))
          (B.hcomp (B.id₂ (B.comp₁ (R.mapHom pR2) b3')) (gpsBinSrcIsoHom T z g₁ f₁ γ)) =
        B.vcomp (B.hcomp (B.id₂ (R.mapHom pR2)) (B.hcomp (B.id₂ b3') (gpsBinSrcIsoHom T z g₁ f₁ γ)))
          (B.assocHom (R.mapHom pR2) b3' u) := by
      have h := (B.assoc_natural (B.id₂ (R.mapHom pR2)) (B.id₂ b3') (gpsBinSrcIsoHom T z g₁ f₁ γ)).symm
      rw [B.hcomp_id] at h; exact h
    erw [← B.vcomp_assoc (B.assocHom (R.mapHom pR2) b3' (S.mapHom pR1)), hPush2, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (R.mapHom pR2)) (A.natHom pR1)),
        B.interchange, B.id_vcomp]
    -- Now combine the head using `hTgt`!
    -- First move `B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split ...) (B.id₂ b3))` across `B.assocHom v (R.mapHom pL1) b3`
    have hMoveSplit :
        B.vcomp (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3)))
          (B.assocHom v (R.mapHom pL1) b3) =
        B.vcomp (B.assocHom v (B.comp₁ b1 b2) b3)
          (B.hcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x)))) (B.id₂ b3)) :=
      B.assoc_natural (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3)
    erw [← B.vcomp_assoc (B.hcomp (B.id₂ v) (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ x))) (B.id₂ b3))),
        hMoveSplit, B.vcomp_assoc]
    -- Collapse the 4 `B.hcomp _ (B.id₂ b3)` terms using `hTgt`!
    have hRcompInv :
        R.mapCompInv pL2 pL1 =
        ((T.comp z b c).comp ((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b))).mapCompInv
          (a := (g₁, (f₁, x))) (b := (g₂, (f₂, x))) (c := (g₂, (f₂, y)))
          (T.id₂ g₂, (T.id₂ f₂, γ)) (β, (α, T.id₂ x)) := by
      dsimp only [R, Pseudofunctor.comp, Pseudofunctor.prodAssoc]
      rw [(T.comp z a b).map_id₂, (T.hom b c).id_vcomp, (T.hom z b).vcomp_id]
    have hRcompHom :
        R.mapCompHom pR2 pR1 =
        ((T.comp z b c).comp ((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b))).mapCompHom
          (a := (g₁, (f₁, x))) (b := (g₁, (f₁, y))) (c := (g₂, (f₂, y)))
          (β, (α, T.id₂ y)) (T.id₂ g₁, (T.id₂ f₁, γ)) := by
      dsimp only [R, Pseudofunctor.comp, Pseudofunctor.prodAssoc]
      rw [(T.comp z a b).map_id₂, (T.hom b c).id_vcomp, (T.hom z b).id_vcomp]
    have hHead4 :
        B.vcomp (B.hcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x)))) (B.id₂ b3))
          (B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
            (B.vcomp (B.hcomp (R.mapHom2 μ) (B.id₂ b3))
              (B.hcomp (R.mapCompHom pR2 pR1) (B.id₂ b3)))) =
        B.hcomp
          (B.vcomp (B.assocHom v b1 b2)
            (B.vcomp (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ b2))
              (B.vcomp (B.assocInv b1' w1' b2)
                (B.vcomp (B.hcomp (B.id₂ b1')
                  (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                    (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
                    ((gpsCompL₂ T z a b α).natHom γ)))
                  (B.vcomp (B.assocHom b1' b2' w2')
                    (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2')))))))
          (B.id₂ b3) := by
      rw [hRcompInv, hRcompHom, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      exact congrArg (fun m => B.hcomp m (B.id₂ b3)) hTgt
    have hHead4' :
        B.vcomp (B.hcomp (B.hcomp (B.id₂ v) (gpsComp2Split T β (T.comp₂ α (T.id₂ x)))) (B.id₂ b3))
          (B.vcomp (B.hcomp (R.mapCompInv pL2 pL1) (B.id₂ b3))
            (B.vcomp (B.hcomp (R.mapHom2 μ) (B.id₂ b3))
              (B.vcomp (B.hcomp (R.mapCompHom pR2 pR1) (B.id₂ b3))
                (B.vcomp (B.assocInv (R.mapHom pR2) w2' b3)
                  (B.vcomp (B.hcomp (B.id₂ (R.mapHom pR2))
                    (B.vcomp (A.natHom pR1) (B.hcomp (B.id₂ b3') (gpsBinSrcIsoHom T z g₁ f₁ γ))))
                    (B.vcomp (B.assocHom (R.mapHom pR2) b3' u)
                      (B.vcomp (B.hcomp (A.natHom pR2) (B.id₂ u)) (B.assocInv a1' a2' u)))))))) =
        B.vcomp
          (B.hcomp
            (B.vcomp (B.assocHom v b1 b2)
              (B.vcomp (B.hcomp ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) (B.id₂ b2))
                (B.vcomp (B.assocInv b1' w1' b2)
                  (B.vcomp (B.hcomp (B.id₂ b1')
                    (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                      (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
                      ((gpsCompL₂ T z a b α).natHom γ)))
                    (B.vcomp (B.assocHom b1' b2' w2')
                      (B.hcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ y))) (B.id₂ w2')))))))
            (B.id₂ b3))
          (B.vcomp (B.assocInv (R.mapHom pR2) w2' b3)
            (B.vcomp (B.hcomp (B.id₂ (R.mapHom pR2))
              (B.vcomp (A.natHom pR1) (B.hcomp (B.id₂ b3') (gpsBinSrcIsoHom T z g₁ f₁ γ))))
              (B.vcomp (B.assocHom (R.mapHom pR2) b3' u)
                (B.vcomp (B.hcomp (A.natHom pR2) (B.id₂ u)) (B.assocInv a1' a2' u))))) := by
      rw [← hHead4]; simp only [B.vcomp_assoc]
    erw [hHead4']
    -- Now expand `B.hcomp (vcomp ...) (B.id₂ b3)` and apply Mac Lane pentagon + associator naturality!
    let φb1 := (gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)
    let φb2 := T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
      (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)
    let φb3 := (gpsBinAssocPsNat T z g₁ f₁).natHom γ
    let sp := gpsComp2Split T β (T.comp₂ α (T.id₂ y))
    have hExpand :
        B.hcomp
          (B.vcomp (B.assocHom v b1 b2)
            (B.vcomp (B.hcomp φb1 (B.id₂ b2))
              (B.vcomp (B.assocInv b1' w1' b2)
                (B.vcomp (B.hcomp (B.id₂ b1') φb2)
                  (B.vcomp (B.assocHom b1' b2' w2')
                    (B.hcomp sp (B.id₂ w2')))))))
          (B.id₂ b3) =
        B.vcomp (B.hcomp (B.assocHom v b1 b2) (B.id₂ b3))
          (B.vcomp (B.hcomp (B.hcomp φb1 (B.id₂ b2)) (B.id₂ b3))
            (B.vcomp (B.hcomp (B.assocInv b1' w1' b2) (B.id₂ b3))
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ b1') φb2) (B.id₂ b3))
                (B.vcomp (B.hcomp (B.assocHom b1' b2' w2') (B.id₂ b3))
                  (B.hcomp (B.hcomp sp (B.id₂ w2')) (B.id₂ b3)))))) := by
      erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
           B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    erw [hExpand]
    simp only [B.vcomp_assoc]
    -- Step A: pentagon on `(v, b1, b2, b3)`
    have hP1 :
        B.vcomp (B.assocInv v b1 (B.comp₁ b2 b3))
          (B.vcomp (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3))
            (B.vcomp (B.assocHom v (B.comp₁ b1 b2) b3)
              (B.hcomp (B.assocHom v b1 b2) (B.id₂ b3)))) =
        B.assocHom (B.comp₁ v b1) b2 b3 := by
      have h := B.pentagon v b1 b2 b3
      have h1 := congrArg (fun m => B.vcomp (B.assocInv v b1 (B.comp₁ b2 b3)) m) h
      rw [← B.vcomp_assoc (B.assocInv v b1 (B.comp₁ b2 b3)) (B.assocHom v b1 (B.comp₁ b2 b3)),
          B.assoc_inv_hom, B.id_vcomp] at h1
      exact h1
    erw [← B.vcomp_assoc (B.assocHom v (B.comp₁ b1 b2) b3),
        ← B.vcomp_assoc (B.hcomp (B.id₂ v) (B.assocHom b1 b2 b3)),
        ← B.vcomp_assoc (B.assocInv v b1 (B.comp₁ b2 b3)),
        hP1]
    -- Step B: push `φb1` past `B.assocHom`
    have hNatPhi1 :
        B.vcomp (B.assocHom (B.comp₁ v b1) b2 b3) (B.hcomp (B.hcomp φb1 (B.id₂ b2)) (B.id₂ b3)) =
        B.vcomp (B.hcomp φb1 (B.id₂ (B.comp₁ b2 b3))) (B.assocHom (B.comp₁ b1' w1') b2 b3) := by
      have h := B.assoc_natural φb1 (B.id₂ b2) (B.id₂ b3)
      erw [B.hcomp_id] at h; exact h.symm
    erw [← B.vcomp_assoc (B.assocHom (B.comp₁ v b1) b2 b3), hNatPhi1, B.vcomp_assoc]
    -- Cancel common prefix `B.assocHom v b1 (b2 • b3)` and `B.hcomp φb1 id`
    apply congrArg (B.vcomp (B.assocHom v b1 (B.comp₁ b2 b3)))
    apply congrArg (B.vcomp (B.hcomp φb1 (B.id₂ (B.comp₁ b2 b3))))
    -- Step C: pentagon on `(b1', w1', b2, b3)`
    have hP2 :
        B.vcomp (B.assocHom (B.comp₁ b1' w1') b2 b3) (B.hcomp (B.assocInv b1' w1' b2) (B.id₂ b3)) =
        B.vcomp (B.assocInv b1' w1' (B.comp₁ b2 b3))
          (B.vcomp (B.hcomp (B.id₂ b1') (B.assocHom w1' b2 b3))
            (B.assocHom b1' (B.comp₁ w1' b2) b3)) := by
      have h := B.pentagon b1' w1' b2 b3
      have h1 := congrArg (fun m => B.vcomp (B.assocInv b1' w1' (B.comp₁ b2 b3))
        (B.vcomp m (B.hcomp (B.assocInv b1' w1' b2) (B.id₂ b3)))) h
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.assocInv b1' w1' (B.comp₁ b2 b3)) (B.assocHom b1' w1' (B.comp₁ b2 b3)),
          B.assoc_inv_hom, B.id_vcomp] at h1
      rw [B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.vcomp_id] at h1
      exact h1.symm
    erw [← B.vcomp_assoc (B.assocHom (B.comp₁ b1' w1') b2 b3), hP2, B.vcomp_assoc, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocInv b1' w1' (B.comp₁ b2 b3)))
    -- Step D: push `φb2` past `B.assocHom b1' (w1' • b2) b3`
    have hNatPhi2 :
        B.vcomp (B.assocHom b1' (B.comp₁ w1' b2) b3) (B.hcomp (B.hcomp (B.id₂ b1') φb2) (B.id₂ b3)) =
        B.vcomp (B.hcomp (B.id₂ b1') (B.hcomp φb2 (B.id₂ b3))) (B.assocHom b1' (B.comp₁ b2' w2') b3) :=
      (B.assoc_natural (B.id₂ b1') φb2 (B.id₂ b3)).symm
    erw [← B.vcomp_assoc (B.assocHom b1' (B.comp₁ w1' b2) b3), hNatPhi2, B.vcomp_assoc]
    -- Step E: pentagon on `(b1', b2', w2', b3)`
    have hP3 :
        B.vcomp (B.assocHom b1' (B.comp₁ b2' w2') b3) (B.hcomp (B.assocHom b1' b2' w2') (B.id₂ b3)) =
        B.vcomp (B.hcomp (B.id₂ b1') (B.assocInv b2' w2' b3))
          (B.vcomp (B.assocHom b1' b2' (B.comp₁ w2' b3))
            (B.assocHom (B.comp₁ b1' b2') w2' b3)) := by
      have h := B.pentagon b1' b2' w2' b3
      have h1 := congrArg (fun m => B.vcomp (B.hcomp (B.id₂ b1') (B.assocInv b2' w2' b3)) m) h
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ b1') (B.assocInv b2' w2' b3)) (B.hcomp (B.id₂ b1') (B.assocHom b2' w2' b3)),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp] at h1
      exact h1
    erw [← B.vcomp_assoc (B.assocHom b1' (B.comp₁ b2' w2') b3), hP3, B.vcomp_assoc, B.vcomp_assoc]
    -- Combine the 3 `B.hcomp (B.id₂ b1')` terms on the left!
    erw [← B.vcomp_assoc (B.hcomp (B.id₂ b1') (B.hcomp φb2 (B.id₂ b3))), B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ b1') (B.assocHom w1' b2 b3)), B.interchange, B.id_vcomp]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b1') (B.vcomp (B.assocHom w1' b2 b3)
      (B.vcomp (B.hcomp φb2 (B.id₂ b3)) (B.assocInv b2' w2' b3)))))
    -- Step F: push `sp` past `assocHom (b1' • b2') w2' b3` and cancel with `assocInv (R.mapHom pR2) w2' b3`,
    -- then push `sp` past `φb3` and `assocHom` into `yonedaCompNatBicat T z β α y`!
    have hNatSp1 :
        B.vcomp (B.assocHom (B.comp₁ b1' b2') w2' b3) (B.hcomp (B.hcomp sp (B.id₂ w2')) (B.id₂ b3)) =
        B.vcomp (B.hcomp sp (B.id₂ (B.comp₁ w2' b3))) (B.assocHom (R.mapHom pR2) w2' b3) := by
      have h := B.assoc_natural sp (B.id₂ w2') (B.id₂ b3)
      erw [B.hcomp_id] at h; exact h.symm
    erw [← B.vcomp_assoc (B.assocHom (B.comp₁ b1' b2') w2' b3), hNatSp1, B.vcomp_assoc,
        ← B.vcomp_assoc (B.assocHom (R.mapHom pR2) w2' b3), B.assoc_hom_inv, B.id_vcomp]
    have hSwapSp :
        B.vcomp (B.hcomp sp (B.id₂ (B.comp₁ w2' b3))) (B.hcomp (B.id₂ (R.mapHom pR2)) φb3) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ b1' b2')) φb3) (B.hcomp sp (B.id₂ (B.comp₁ b3' u))) := by
      erw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]; rfl
    erw [← B.vcomp_assoc (B.hcomp sp (B.id₂ (B.comp₁ w2' b3))), hSwapSp, B.vcomp_assoc]
    have hNatPhi3 :
        B.vcomp (B.assocHom b1' b2' (B.comp₁ w2' b3)) (B.hcomp (B.id₂ (B.comp₁ b1' b2')) φb3) =
        B.vcomp (B.hcomp (B.id₂ b1') (B.hcomp (B.id₂ b2') φb3)) (B.assocHom b1' b2' (B.comp₁ b3' u)) := by
      have h := (B.assoc_natural (B.id₂ b1') (B.id₂ b2') φb3).symm
      erw [B.hcomp_id] at h; exact h
    erw [← B.vcomp_assoc (B.assocHom b1' b2' (B.comp₁ w2' b3)), hNatPhi3, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b1') (B.hcomp (B.id₂ b2') φb3)))
    -- Step G: pentagon on `(b1', b2', b3', u)` + naturality of `assocHom` on `sp`!
    have hNatSp2 :
        B.vcomp (B.hcomp sp (B.id₂ (B.comp₁ b3' u))) (B.assocHom (R.mapHom pR2) b3' u) =
        B.vcomp (B.assocHom (B.comp₁ b1' b2') b3' u) (B.hcomp (B.hcomp sp (B.id₂ b3')) (B.id₂ u)) := by
      have h := B.assoc_natural sp (B.id₂ b3') (B.id₂ u)
      erw [B.hcomp_id] at h; exact h
    erw [← B.vcomp_assoc (B.hcomp sp (B.id₂ (B.comp₁ b3' u))), hNatSp2, B.vcomp_assoc]
    have hP4 :
        B.vcomp (B.assocHom b1' b2' (B.comp₁ b3' u)) (B.assocHom (B.comp₁ b1' b2') b3' u) =
        B.vcomp (B.hcomp (B.id₂ b1') (B.assocHom b2' b3' u))
          (B.vcomp (B.assocHom b1' (B.comp₁ b2' b3') u)
            (B.hcomp (B.assocHom b1' b2' b3') (B.id₂ u))) :=
      (B.pentagon b1' b2' b3' u).symm
    erw [← B.vcomp_assoc (B.assocHom b1' b2' (B.comp₁ b3' u)), hP4]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b1') (B.assocHom b2' b3' u)))
    apply congrArg (B.vcomp (B.assocHom b1' (B.comp₁ b2' b3') u))
    erw [← B.vcomp_assoc (B.hcomp (B.hcomp sp (B.id₂ b3')) (B.id₂ u)), B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.assocHom b1' b2' b3') (B.id₂ u)), B.interchange, B.id_vcomp]
    rfl
  exact hGoalLHS.symm.trans (hCore1.symm.trans hGoalRHS)

end YonedaCompHelpers

section YonedaCompNat

/-- Helper: `Strict2Cat` simplification of `eqToHom₂` around a 2-step `vcomp`. -/
private theorem s2_vcomp_eqToHom₂_3' (S : Strict2Cat) {a b : S.Obj} {f g h : S.Hom a b}
    (hf : f = f) (hg : g = g) (hh : h = h) (β : S.Hom2 g h) (α : S.Hom2 f g) :
    S.vcomp (S.eqToHom₂ hh) (S.vcomp β (S.vcomp (S.eqToHom₂ hg) (S.vcomp α (S.eqToHom₂ hf)))) =
      S.vcomp β α := by
  have h1 : S.eqToHom₂ hf = S.id₂ f := rfl
  have h2 : S.eqToHom₂ hg = S.id₂ g := rfl
  have h3 : S.eqToHom₂ hh = S.id₂ h := rfl
  rw [h1, h2, h3, S.vcomp_id, S.id_vcomp, S.id_vcomp]

/-- Helper: `Strict2PsNat.vcomp` naturality component on a morphism `f`. -/
private theorem s2_psnat_vcomp_natHom' {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) (θ : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    (η.vcomp θ).natHom f =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (η.app x) (θ.app x)))
        (B.vcomp (B.hcomp (η.natHom f) (B.id₂ (θ.app x)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (η.app y) (G.mapHom f) (θ.app x)).symm)
            (B.vcomp (B.hcomp (B.id₂ (η.app y)) (θ.natHom f))
              (B.eqToHom₂ (B.assoc₁ (η.app y) (θ.app y) (F.mapHom f)))))) := rfl

/-- Pointwise `Strict2Mod` for `yonedaCompNatRaw` at `z : T.Obj`. -/
def yonedaCompNat_app (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) :
    Strict2Mod
      (((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))).app z)
      (((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).app z) :=
  Strict2Mod.mkBicatPath
    (fun x => lift23 (T.hom z c) (yonedaCompNatBicat T z β α x))
    (fun {x y} γ => by
      let S := strictifyBicat (T.hom z c)
      let B := T.hom z c
      have hSrc :
          ((((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))).app z).natHom (.cons γ .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B ((gpsBinAssocPsNat T z g₂ f₂).natHom γ))
              (S.id₂ (.cons (T.comp₂ (T.comp₂ β α) (T.id₂ x)) .nil)))
            (S.hcomp (S.id₂ (.cons (T.assoc₂ g₂ f₂ y) .nil))
              (lift2 B ((gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ))) :
            S.Hom2
              (.cons (T.assoc₂ g₂ f₂ y) (.cons (T.comp₂ (T.comp₂ β α) (T.id₂ y))
                (.cons (T.comp₂ (T.id₂ (T.comp₁ g₁ f₁)) γ) .nil)))
              (.cons (T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ))
                (.cons (T.assoc₂ g₂ f₂ x) (.cons (T.comp₂ (T.comp₂ β α) (T.id₂ x)) .nil)))) := by
        change ((binCompApp T g₂ f₂ z).vcomp ((y₂ T (T.comp₂ β α)).app z)).natHom (.cons γ .nil) = _
        erw [s2_psnat_vcomp_natHom', binCompApp_natHom_single T g₂ f₂ z γ,
          strictifyPsNat_natHom_single (gpsCompL₂ T z a c (T.comp₂ β α)) γ]
        exact s2_vcomp_eqToHom₂_3' S rfl rfl rfl _ _
      have hWhiskL :
          (((Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)).app z).natHom (.cons γ .nil)) =
          lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
            (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)) := by
        dsimp only [Diag2Cell.whiskerL, Strict2PsNat.whiskerL]
        erw [strictifyPsNat_natHom_single (gpsCompL₂ T z a b α) γ]
        have hEq0 : ∀ {u v : S.Obj} {p : S.Hom u v} (h : p = p), S.eqToHom₂ h = S.id₂ p :=
          fun _ => rfl
        erw [hEq0, hEq0, S.vcomp_id, S.id_vcomp]
        exact strictifyMap_gpsCompL_lift2 T g₁
          (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y))
          (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ)
          ((gpsCompL₂ T z a b α).natHom γ)
      have hWhiskR :
          (((Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)).app z).natHom (.cons γ .nil)) =
          lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)) :=
        strictifyPsNat_natHom_single (gpsCompL₂ T z b c β) (T.comp₂ (T.id₂ f₂) γ)
      have hTgtMid :
          ((((Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)).vcomp
              (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).app z).natHom (.cons γ .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
              (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)))
            (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
              (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)))) :
            S.Hom2
              (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y)))
                  (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)) .nil)))
              (.cons (T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ))
                (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
                  (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)))) := by
        change (((Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)).app z).vcomp
          ((Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)).app z)).natHom (.cons γ .nil) = _
        erw [s2_psnat_vcomp_natHom', hWhiskR, hWhiskL]
        exact s2_vcomp_eqToHom₂_3' S rfl rfl rfl _ _
      have hTgt :
          ((((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
              (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).app z).natHom (.cons γ .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
              (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil))) :
              S.Hom2
                (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                  (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil))))
                (.cons (T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ))
                  (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil)))))
            (S.vcomp
              (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
                (S.hcomp (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                  (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)))
                  (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))) :
                S.Hom2
                  (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y)))
                      (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)) (.cons (T.assoc₂ g₁ f₁ x) .nil))))
                  (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ))
                      (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil)))))
              (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
                (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))) .nil))
                  (lift2 B ((gpsBinAssocPsNat T z g₁ f₁).natHom γ))) :
                S.Hom2
                  (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y)))
                      (.cons (T.assoc₂ g₁ f₁ y) (.cons (T.comp₂ (T.id₂ (T.comp₁ g₁ f₁)) γ) .nil))))
                  (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
                    (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y)))
                      (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)) (.cons (T.assoc₂ g₁ f₁ x) .nil))))))) := by
        change ((((Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)).vcomp
            (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).app z).vcomp (binCompApp T g₁ f₁ z)).natHom (.cons γ .nil) = _
        erw [s2_psnat_vcomp_natHom', hTgtMid, binCompApp_natHom_single T g₁ f₁ z γ]
        erw [s2_vcomp_eqToHom₂_3' S rfl rfl rfl]
        have hEq0 : ∀ {u v : S.Obj} {p : S.Hom u v} (h : p = p), S.eqToHom₂ h = S.id₂ p :=
          fun _ => rfl
        have hA1 : S.hcomp
            (S.hcomp (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
              (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)))
            (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil)) =
            (S.hcomp (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
              (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil))) :
              S.Hom2 _ _) := by
          have h := S.hcomp_assoc (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
            (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil))
            (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))
          change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
          rw [S.id_vcomp, S.vcomp_id] at h
          erw [S.hcomp_id] at h
          exact h
        have hA2 : S.hcomp
            (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
              (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ))))
            (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil)) =
            (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
              (S.hcomp (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
                (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)))
                (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))) : S.Hom2 _ _) := by
          have h := S.hcomp_assoc (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
            (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
              (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)))
            (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))
          change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
          rw [S.id_vcomp, S.vcomp_id] at h
          exact h
        have hA3 : S.hcomp
            (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))) .nil)))
            (lift2 B ((gpsBinAssocPsNat T z g₁ f₁).natHom γ)) =
            (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))) .nil))
                (lift2 B ((gpsBinAssocPsNat T z g₁ f₁).natHom γ))) : S.Hom2 _ _) := by
          have h := S.hcomp_assoc (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
            (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y))) .nil))
            (lift2 B ((gpsBinAssocPsNat T z g₁ f₁).natHom γ))
          change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
          rw [S.id_vcomp, S.vcomp_id] at h
          erw [S.hcomp_id] at h
          exact h
        let p1 : S.Hom2
            (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
              (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ))
                (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)))
            (.cons (T.comp₂ (T.id₂ g₂) (T.comp₂ (T.id₂ f₂) γ))
              (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
                (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil))) :=
          S.hcomp (lift2 B ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ)))
            (S.id₂ (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil))
        let p2 : S.Hom2
            (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
              (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ y)))
                (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₁) γ)) .nil)))
            (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y)))
              (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f₂) γ))
                (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil))) :=
          S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ y))) .nil))
            (lift2 B (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
              (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ)))
        have hInt := S.interchange p1 p2
          (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))
          (S.id₂ (.cons (T.assoc₂ g₁ f₁ x) .nil))
        rw [S.id_vcomp] at hInt
        erw [← hInt, hA1, hA2, hA3, S.vcomp_assoc]; rfl
      rw [hSrc, hTgt]
      exact (s2_lift23_nat_of_bicat B
        (yonedaCompNatBicat T z β α x) (yonedaCompNatBicat T z β α y)
        ((gpsCompL₂ T z a c (T.comp₂ β α)).natHom γ)
        ((gpsBinAssocPsNat T z g₂ f₂).natHom γ)
        ((gpsBinAssocPsNat T z g₁ f₁).natHom γ)
        (T.comp2NatL (T.comp₂ α (T.id₂ x)) (T.comp₂ α (T.id₂ y)) (T.id₂ g₁)
          (T.comp₂ (T.id₂ f₁) γ) (T.comp₂ (T.id₂ f₂) γ) ((gpsCompL₂ T z a b α).natHom γ))
        ((gpsCompL₂ T z b c β).natHom (T.comp₂ (T.id₂ f₂) γ))
        (yonedaCompNat_app_bicat T z β α γ)).symm)

/-- Inverse pointwise `Strict2Mod` for `yonedaCompNatRaw` at `z : T.Obj`. -/
def yonedaCompNatInv_app (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) :
    Strict2Mod
      (((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).app z)
      (((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))).app z) :=
  Strict2Mod.invOfPointwise (yonedaCompNat_app T β α z)
    (fun x => lift32 (T.hom z c) (yonedaCompNatBicatInv T z β α x))
    (fun x => lift32_lift23 (T.hom z c) (yonedaCompNatBicatInv T z β α x)
      (yonedaCompNatBicat T z β α x) (yonedaCompNatBicat_inv_hom T z β α x))
    (fun x => lift23_lift32 (T.hom z c) (yonedaCompNatBicatInv T z β α x)
      (yonedaCompNatBicat T z β α x) (yonedaCompNatBicat_hom_inv T z β α x))

/-- Helper: `(st T).hom a b` `Hom2` equality reduces to pointwise `app` equality. -/
private theorem st_hom2_ext (T : GPSTricategory) {a b : T.Obj}
    {p q : ((st T).hom a b).Obj} {θ η : ((st T).hom a b).Hom p q}
    {Φ Ψ : ((st T).hom a b).Hom2 θ η}
    (h : ∀ (z : T.Obj) (x : T.Hom₁ z a), (Φ.app z).app x = (Ψ.app z).app x) :
    Φ = Ψ :=
  Diag3Cell.ext fun z => Strict2Mod.ext fun x => h z x

/-- Inverse triangle law in any bicategory. -/
private theorem bicat_triangle_inv_coh (C : Bicategory) {w0 w1 w2 : C.Obj}
    (a : C.Hom w1 w2) (p : C.Hom w0 w1) :
    C.vcomp (C.assocInv a (C.id₁ w1) p) (C.hcomp (C.id₂ a) (C.leftUnitorInv p)) =
      C.hcomp (C.rightUnitorInv a) (C.id₂ p) := by
  let g := C.vcomp (C.assocInv a (C.id₁ w1) p) (C.hcomp (C.id₂ a) (C.leftUnitorInv p))
  have h1 : C.vcomp (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) g = C.id₂ (C.comp₁ a p) := by
    dsimp only [g]
    rw [← C.triangle a p, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom a _ _), C.assoc_hom_inv,
        C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
  have h2 : C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p)) (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) =
      C.id₂ (C.comp₁ (C.comp₁ a (C.id₁ w1)) p) := by
    rw [C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id]
  calc g = C.vcomp (C.id₂ (C.comp₁ (C.comp₁ a (C.id₁ w1)) p)) g := (C.id_vcomp g).symm
    _ = C.vcomp (C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p))
          (C.hcomp (C.rightUnitorHom a) (C.id₂ p))) g := by rw [h2]
    _ = C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p))
          (C.vcomp (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) g) := C.vcomp_assoc _ _ _
    _ = C.hcomp (C.rightUnitorInv a) (C.id₂ p) := by rw [h1, C.vcomp_id]

private theorem evalMapHom_r2 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r2Hom B a1 a2)) (evalMapHom P (.cons a1 (.cons a2 .nil))) =
      C.vcomp (P.mapCompHom a1 a2) (r2Hom C (P.mapHom a1) (P.mapHom a2)) := by
  dsimp only [r2Hom, evalMapHom, BicatPath1.eval₁]
  have hNat := P.mapComp_natural (B.id₂ a1) (B.rightUnitorHom a2)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, P.map_rightUnitor]

private theorem evalMapHom_r3 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r3Hom B b1 b2 b3)) (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil)))) =
      C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
          (r3Hom C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))) := by
  change C.vcomp (P.mapHom2 (B.hcomp (B.id₂ b1) (r2Hom B b2 b3)))
      (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 (B.comp₁ b3 (B.id₁ w0))))
        (C.hcomp (C.id₂ (P.mapHom b1)) (evalMapHom P (.cons b2 (.cons b3 .nil))))) = _
  have hNat := P.mapComp_natural (B.id₂ b1) (r2Hom B b2 b3)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, evalMapHom_r2 P b2 b3]
  change _ = C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
      (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
        (C.hcomp (C.id₂ (P.mapHom b1)) (r2Hom C (P.mapHom b2) (P.mapHom b3))))
  rw [C.interchange, C.id_vcomp]

private theorem evalMapInv_r3 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil)))) (P.mapHom2 (r3Inv B b1 b2 b3)) =
      C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
          (P.mapCompInv b1 (B.comp₁ b2 b3))) := by
  have h1 := evalMapHom_r3 P b1 b2 b3
  have hPre := congrArg (fun w => C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
    (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
      (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
        (C.vcomp w (C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil))))
          (P.mapHom2 (r3Inv B b1 b2 b3))))))) h1
  simp only [C.vcomp_assoc] at hPre
  rw [← C.vcomp_assoc (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil)))), evalMap_hom_inv, C.id_vcomp,
      ← P.map_vcomp, r3_hom_inv, P.map_id₂, C.vcomp_id,
      ← C.vcomp_assoc (P.mapCompInv b1 _), P.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3)), C.interchange, C.id_vcomp,
      P.mapComp_inv_hom, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (r3Inv C _ _ _) (r3Hom C _ _ _), r3_inv_hom, C.id_vcomp] at hPre
  exact hPre.symm

/-- `strictifyMap P` applied to `lift23 B m`. -/
private theorem strictifyMap_lift23 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 w4 : B.Obj}
    {a1 : B.Hom w1 w4} {a2 : B.Hom w0 w1}
    {b1 : B.Hom w3 w4} {b2 : B.Hom w2 w3} {b3 : B.Hom w0 w2}
    (m : B.Hom2 (B.comp₁ a1 a2) (B.comp₁ b1 (B.comp₁ b2 b3))) :
    (strictifyMap P).mapHom2 (lift23 B m) =
      lift23 C (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
        (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
          (C.vcomp (P.mapHom2 m) (P.mapCompHom a1 a2)))) := by
  change C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil))))
      (C.vcomp (P.mapHom2 (B.vcomp (r3Inv B b1 b2 b3) (B.vcomp m (r2Hom B a1 a2))))
        (evalMapHom P (.cons a1 (.cons a2 .nil)))) =
    C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
      (C.vcomp (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
        (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
          (C.vcomp (P.mapHom2 m) (P.mapCompHom a1 a2))))
        (r2Hom C (P.mapHom a1) (P.mapHom a2)))
  rw [P.map_vcomp, P.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapInv P _), evalMapInv_r3 P b1 b2 b3]
  simp only [C.vcomp_assoc]
  rw [evalMapHom_r2 P a1 a2]

/-- Right-unitor contraction for 5-edge paths. -/
private def r5Hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) :=
  C.hcomp (C.id₂ f1) (r4Hom C f2 f3 f4 f5)

private def r5Inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) :=
  C.hcomp (C.id₂ f1) (r4Inv C f2 f3 f4 f5)

private theorem r5_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Inv C f1 f2 f3 f4 f5) (r5Hom C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) := by
  dsimp only [r5Inv, r5Hom]; rw [C.interchange, C.id_vcomp, r4_inv_hom, C.hcomp_id]

private theorem r5_hom_inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Hom C f1 f2 f3 f4 f5) (r5Inv C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) := by
  dsimp only [r5Inv, r5Hom]; rw [C.interchange, C.id_vcomp, r4_hom_inv, C.hcomp_id]

/-- General left-whiskering conjugation: strips a leading `S.id₂ [a]` for any path lengths. -/
private theorem r_conj_hcomp_id_left (C : Bicategory) {w0 w1 w2 : C.Obj}
    (a : C.Hom w1 w2) {p q : BicatPath1 C w0 w1} {fp fq : C.Hom w0 w1}
    (rH : C.Hom2 q.eval₁ fq) (rI : C.Hom2 fp p.eval₁)
    (X : (strictifyBicat C).Hom2 p q) :
    C.vcomp (C.hcomp (C.id₂ a) rH)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil)) X)
        (C.hcomp (C.id₂ a) rI)) =
      C.hcomp (C.id₂ a) (C.vcomp rH (C.vcomp X rI)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv]
  rw [C.triangle, bicat_triangle_inv_coh]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]

/-- Conjugating `S.hcomp (lift32 C m) (S.id₂ [u])` by `r3Hom`/`r4Inv`. -/
private theorem r3_conj_hcomp_lift32_id (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (u : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1)) :
    C.vcomp (r3Hom C t2 t1 u)
      (C.vcomp ((strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ (.cons u .nil)))
        (r4Inv C s3 s2 s1 u)) =
      C.vcomp (C.assocHom t2 t1 u)
        (C.vcomp (C.hcomp m (C.id₂ u))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) u)
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 u)))) := by
  have hStepT : C.vcomp (r3Hom C t2 t1 u)
      (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) (.cons u .nil)) =
      C.vcomp (C.assocHom t2 t1 u) (C.hcomp (r2Hom C t2 t1) (C.rightUnitorHom u)) := by
    dsimp only [r3Hom, r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 (C.comp₁ u (C.id₁ w0))]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) (C.rightUnitorHom u)
  have hStepS : C.vcomp (r4Hom C s3 s2 s1 u)
      (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons u .nil)) =
      C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 u))
        (C.vcomp (C.assocHom s3 (C.comp₁ s2 s1) u)
          (C.hcomp (r3Hom C s3 s2 s1) (C.rightUnitorHom u))) := by
    dsimp only [r4Hom, r3Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 (C.comp₁ u (C.id₁ w0))]
    have hInner : C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) (C.rightUnitorHom u)))
        (C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.rightUnitorHom s1) (C.id₂ (C.comp₁ u (C.id₁ w0)))))
          (C.assocHom s2 (C.comp₁ s1 (C.id₁ w1)) (C.comp₁ u (C.id₁ w0)))) =
        C.vcomp (C.assocHom s2 s1 u) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom u)) := by
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) (C.rightUnitorHom u)
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ s3) _), C.interchange, C.id_vcomp]
    erw [hInner]
    have hSplit : C.hcomp (C.id₂ s3)
        (C.vcomp (C.assocHom s2 s1 u) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom u))) =
        C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 u))
          (C.hcomp (C.id₂ s3) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom u))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit, C.vcomp_assoc]
    congr 1
    exact C.assoc_natural (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom u)
  have hStepSInv : C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons u .nil))
      (r4Inv C s3 s2 s1 u) =
      C.vcomp (C.hcomp (r3Inv C s3 s2 s1) (C.rightUnitorInv u))
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) u)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 u))) := by
    have hL : C.vcomp
        (C.vcomp (r4Hom C s3 s2 s1 u)
          (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons u .nil)))
        (C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons u .nil))
          (r4Inv C s3 s2 s1 u)) =
        C.id₂ (C.comp₁ s3 (C.comp₁ s2 (C.comp₁ s1 u))) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp, r4_hom_inv]
    rw [hStepS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r3Inv C s3 s2 s1) (C.rightUnitorInv u))
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) u)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 u)))) w) hL
    simp only [C.vcomp_assoc, C.vcomp_id] at hPre
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 u)), C.interchange, C.id_vcomp,
        C.assoc_inv_hom, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocInv s3 (C.comp₁ s2 s1) u), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r3Inv C s3 s2 s1) (C.rightUnitorInv u)), C.interchange,
        r3_inv_hom, C.rightUnitor_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  dsimp only [strictifyBicat, strictifyBicatCore]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r3Hom C t2 t1 u), hStepT, C.vcomp_assoc, hStepSInv]
  rw [← C.vcomp_assoc (C.hcomp (lift32 C m) _), C.interchange, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (r2Hom C t2 t1) _), C.interchange, C.rightUnitor_hom_inv]
  have hL32 : C.vcomp (r2Hom C t2 t1) (C.vcomp (lift32 C m) (r3Inv C s3 s2 s1)) = m := by
    dsimp only [lift32]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (r2Hom C t2 t1), r2_hom_inv, C.id_vcomp, r3_hom_inv, C.vcomp_id]
  rw [hL32]

/-- Conjugating `S.hcomp (lift2 C m) (S.id₂ [w3, w4, w5])` by `r5Hom`/`r5Inv`. -/
private theorem r5_conj_hcomp_lift2_id3 (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    {a1 : C.Hom w4 w6} {a2 : C.Hom w3 w4} {b1 : C.Hom w5 w6} {b2 : C.Hom w3 w5}
    (u3 : C.Hom w2 w3) (u4 : C.Hom w1 w2) (u5 : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 b2)) :
    C.vcomp (r5Hom C b1 b2 u3 u4 u5)
      (C.vcomp ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons u3 (.cons u4 (.cons u5 .nil)))))
        (r5Inv C a1 a2 u3 u4 u5)) =
      C.vcomp (C.assocHom b1 b2 (C.comp₁ u3 (C.comp₁ u4 u5)))
        (C.vcomp (C.hcomp m (C.id₂ (C.comp₁ u3 (C.comp₁ u4 u5))))
          (C.assocInv a1 a2 (C.comp₁ u3 (C.comp₁ u4 u5)))) := by
  let q : BicatPath1 C w0 w3 := .cons u3 (.cons u4 (.cons u5 .nil))
  let fq := C.comp₁ u3 (C.comp₁ u4 u5)
  have hStep : ∀ {wm : C.Obj} {x1 : C.Hom wm w6} {x2 : C.Hom w3 wm} (h : C.Hom2 q.eval₁ fq),
      C.vcomp (C.hcomp (C.id₂ x1) (C.hcomp (C.id₂ x2) h))
        (BicatPath1.evalCompHom C (.cons x1 (.cons x2 .nil)) q) =
      C.vcomp (C.assocHom x1 x2 fq) (C.hcomp (r2Hom C x1 x2) h) := fun {wm x1 x2} h => by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle x2 q.eval₁, ← C.vcomp_assoc (C.hcomp (C.id₂ x1) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ x1) (C.rightUnitorHom x2) h
  have hT := hStep (x1 := b1) (x2 := b2) (r3Hom C u3 u4 u5)
  have hS := hStep (x1 := a1) (x2 := a2) (r3Hom C u3 u4 u5)
  have hSInv : C.vcomp (BicatPath1.evalCompInv C (.cons a1 (.cons a2 .nil)) q)
      (r5Inv C a1 a2 u3 u4 u5) =
      C.vcomp (C.hcomp (r2Inv C a1 a2) (r3Inv C u3 u4 u5)) (C.assocInv a1 a2 fq) := by
    have hL : C.vcomp
        (C.vcomp (r5Hom C a1 a2 u3 u4 u5) (BicatPath1.evalCompHom C (.cons a1 (.cons a2 .nil)) q))
        (C.vcomp (BicatPath1.evalCompInv C (.cons a1 (.cons a2 .nil)) q) (r5Inv C a1 a2 u3 u4 u5)) =
        C.id₂ (C.comp₁ a1 (C.comp₁ a2 fq)) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp, r5_hom_inv]
    change C.vcomp (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ a2) (r3Hom C u3 u4 u5))) _) _ = _ at hL
    rw [hS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r2Inv C a1 a2) (r3Inv C u3 u4 u5)) (C.assocInv a1 a2 fq)) w) hL
    rw [C.vcomp_id] at hPre
    simp only [C.vcomp_assoc] at hPre
    rw [← C.vcomp_assoc (C.assocInv a1 a2 fq), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r2Inv C a1 a2) (r3Inv C u3 u4 u5)), C.interchange,
        r2_inv_hom, r3_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  dsimp only [strictifyBicat, strictifyBicatCore]
  simp only [C.vcomp_assoc]
  change C.vcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (r3Hom C u3 u4 u5))) _ = _
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ b1) _), hT, C.vcomp_assoc, hSInv]
  rw [← C.vcomp_assoc (C.hcomp (lift2 C m) _), C.interchange, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (r2Hom C b1 b2) _), C.interchange, r3_hom_inv, r2_conj_lift2]

/-- LHS comparison for `yonedaCompNatRaw.pert`: relates `pentTgtNat β α (id x) (id k)` to
`yonedaCompNatBicat T z' β α (T.comp₁ x k)` and `y2NatMod (T.comp₂ β α) k`. -/
private theorem yonedaCompNat_pert_lhs_lem (T : GPSTricategory) {z' z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    let B := T.hom z' c
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
    let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
    let a1 := T.assoc₂ g₂ f₂ (T.comp₁ x k)
    let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ (T.comp₁ x k))
    let u := T.assoc₂ (T.comp₁ g₂ f₂) x k
    let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
    let M_u3Inv : B.Hom2 (T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))) (B.comp₁ b1 b2) :=
      B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
        (T.comp₃ ((T.hom b c).id₂ β)
          (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
    B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3))
      (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3)
        (B.vcomp (B.hcomp (yonedaCompNatBicat T z' β α (T.comp₁ x k)) (B.id₂ a3))
          (B.vcomp (B.assocInv a1 a2 a3)
            (B.hcomp (B.id₂ a1) ((y2NatMod T z' z a c (T.comp₂ β α) k).app x))))) =
    B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
      (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
        (B.vcomp (T.pentTgtNat β α (T.id₂ x) (T.id₂ k))
          (B.assocInv a1 u c4))) := by
  let B := T.hom z' c
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let a1 := T.assoc₂ g₂ f₂ (T.comp₁ x k)
  let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ (T.comp₁ x k))
  let u := T.assoc₂ (T.comp₁ g₂ f₂) x k
  let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
  let mIdInv : B.Hom2 (T.comp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ x) (T.id₂ k))) a2 :=
    (T.comp z' a c).mapHom2 (a := (T.comp₁ g₁ f₁, T.comp₁ x k)) (b := (T.comp₁ g₂ f₂, T.comp₁ x k))
      ((T.hom a c).id₂ (T.comp₂ β α), (T.comp z' z a).mapIdInv (x, k))
  let mIdTgtInv : B.Hom2 (T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))))
      (T.comp₂ β (T.comp₂ α (T.id₂ (T.comp₁ x k)))) :=
    T.comp₃ ((T.hom b c).id₂ β) (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k)))
  let sp := gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let nat1 := (T.assoc z' a b c).toFun.natHom
    (a := ((g₁, f₁), T.comp₁ x k)) (b := ((g₂, f₂), T.comp₁ x k)) ((β, α), T.id₂ (T.comp₁ x k))
  let nat1' := (T.assoc z' a b c).toFun.natHom
    (a := ((g₁, f₁), T.comp₁ x k)) (b := ((g₂, f₂), T.comp₁ x k)) ((β, α), T.comp₂ (T.id₂ x) (T.id₂ k))
  let nat2 := (T.assoc z' z a c).toFun.natHom
    (a := ((T.comp₁ g₁ f₁, x), k)) (b := ((T.comp₁ g₂ f₂, x), k)) ((T.comp₂ β α, T.id₂ x), T.id₂ k)
  have hNatId :
      B.vcomp (B.hcomp mIdTgtInv (B.id₂ b3)) nat1' =
      B.vcomp nat1 (B.hcomp (B.id₂ a1) mIdInv) := by
    let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z' a)
    have h := (T.assoc z' a b c).toFun.nat_naturality
      (a := ((g₁, f₁), T.comp₁ x k)) (b := ((g₂, f₂), T.comp₁ x k))
      ((((T.hom b c).id₂ β, (T.hom a b).id₂ α), (T.comp z' z a).mapIdInv (x, k)) :
        Q.Hom2 ((β, α), T.comp₂ (T.id₂ x) (T.id₂ k)) ((β, α), T.id₂ (T.comp₁ x k)))
    dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc] at h
    have hMapEq :
        (T.comp z' a c).mapHom2 (a := (T.comp₁ g₁ f₁, T.comp₁ x k)) (b := (T.comp₁ g₂ f₂, T.comp₁ x k))
          (f := (T.comp₂ β α, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (g := (T.comp₂ β α, T.id₂ (T.comp₁ x k)))
          ((T.comp a b c).mapHom2 (a := (g₁, f₁)) (b := (g₂, f₂))
            ((T.hom b c).id₂ β, (T.hom a b).id₂ α), (T.comp z' z a).mapIdInv (x, k)) = mIdInv :=
      congrArg (fun (m : (T.hom a c).Hom2 (T.comp₂ β α) (T.comp₂ β α)) =>
        (T.comp z' a c).mapHom2
          (a := (T.comp₁ g₁ f₁, T.comp₁ x k)) (b := (T.comp₁ g₂ f₂, T.comp₁ x k))
          (f := (T.comp₂ β α, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (g := (T.comp₂ β α, T.id₂ (T.comp₁ x k)))
          (m, (T.comp z' z a).mapIdInv (x, k)))
        ((T.comp a b c).map_id₂ (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α))
    exact h.trans (congrArg (fun m => B.vcomp nat1 (B.hcomp (B.id₂ a1) m)) hMapEq)
  have hPushM :
      B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
        (B.vcomp (B.hcomp (B.vcomp sp mIdTgtInv) (B.id₂ (B.comp₁ b3 a3)))
          (B.assocHom (T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))) b3 a3)) =
      B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3))
        (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3)
          (B.vcomp (B.hcomp (B.assocHom b1 b2 b3) (B.id₂ a3))
            (B.vcomp (B.hcomp (B.hcomp sp (B.id₂ b3)) (B.id₂ a3))
              (B.hcomp (B.hcomp mIdTgtInv (B.id₂ b3)) (B.id₂ a3))))) := by
    have hNat1 := (B.assoc_natural (B.vcomp sp mIdTgtInv) (B.id₂ b3) (B.id₂ a3)).symm
    rw [B.hcomp_id] at hNat1
    rw [← hNat1, ← B.vcomp_assoc, (B.pentagon b1 b2 b3 a3).symm]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3)))
    apply congrArg (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3))
    apply congrArg (B.vcomp (B.hcomp (B.assocHom b1 b2 b3) (B.id₂ a3)))
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  have hTail :
      B.vcomp (B.hcomp (B.hcomp mIdTgtInv (B.id₂ b3)) (B.id₂ a3))
        (B.vcomp (B.hcomp nat1' (B.id₂ a3))
          (B.vcomp (B.assocInv a1 (T.comp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ x) (T.id₂ k))) a3)
            (B.hcomp (B.id₂ a1) nat2))) =
      B.vcomp (B.hcomp nat1 (B.id₂ a3))
        (B.vcomp (B.assocInv a1 a2 a3)
          (B.hcomp (B.id₂ a1) (B.vcomp (B.hcomp mIdInv (B.id₂ a3)) nat2))) := by
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp mIdTgtInv (B.id₂ b3)) (B.id₂ a3)),
        B.interchange, B.id_vcomp, hNatId]
    have hSp : B.hcomp (B.vcomp nat1 (B.hcomp (B.id₂ a1) mIdInv)) (B.id₂ a3) =
        B.vcomp (B.hcomp nat1 (B.id₂ a3)) (B.hcomp (B.hcomp (B.id₂ a1) mIdInv) (B.id₂ a3)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp nat1 (B.id₂ a3)))
    have hNatA := B.assocInv_natural (B.id₂ a1) mIdInv (B.id₂ a3)
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ a1) mIdInv) (B.id₂ a3)), hNatA, B.vcomp_assoc,
        B.interchange, B.id_vcomp]
  have hYcb : yonedaCompNatBicat T z' β α (T.comp₁ x k) =
      B.vcomp (B.assocHom b1 b2 b3) (B.vcomp (B.hcomp sp (B.id₂ b3)) nat1) := rfl
  have hy2 : (y2NatMod T z' z a c (T.comp₂ β α) k).app x =
      B.vcomp (B.hcomp mIdInv (B.id₂ a3)) nat2 := rfl
  have hPentTgt : T.pentTgtNat β α (T.id₂ x) (T.id₂ k) =
      B.vcomp (B.assocHom (T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))) b3 a3)
        (B.vcomp (B.hcomp nat1' (B.id₂ a3))
          (B.vcomp (B.assocInv a1 (T.comp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ x) (T.id₂ k))) a3)
            (B.vcomp (B.hcomp (B.id₂ a1) nat2)
              (B.assocHom a1 u c4)))) := rfl
  show B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3))
      (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3)
        (B.vcomp (B.hcomp (yonedaCompNatBicat T z' β α (T.comp₁ x k)) (B.id₂ a3))
          (B.vcomp (B.assocInv a1 a2 a3)
            (B.hcomp (B.id₂ a1) ((y2NatMod T z' z a c (T.comp₂ β α) k).app x))))) =
    B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
      (B.vcomp (B.hcomp (B.vcomp sp mIdTgtInv) (B.id₂ (B.comp₁ b3 a3)))
        (B.vcomp (T.pentTgtNat β α (T.id₂ x) (T.id₂ k))
          (B.assocInv a1 u c4)))
  rw [hYcb, hy2, hPentTgt]
  simp only [B.vcomp_assoc]
  rw [B.assoc_hom_inv, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp (B.vcomp sp mIdTgtInv) _),
      ← B.vcomp_assoc (B.assocHom b1 b2 (B.comp₁ b3 a3)), hPushM]
  simp only [B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3)))
  apply congrArg (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3))
  rw [hTail]
  have hSpY : B.hcomp (B.vcomp (B.assocHom b1 b2 b3) (B.vcomp (B.hcomp sp (B.id₂ b3)) nat1)) (B.id₂ a3) =
      B.vcomp (B.hcomp (B.assocHom b1 b2 b3) (B.id₂ a3))
        (B.vcomp (B.hcomp (B.hcomp sp (B.id₂ b3)) (B.id₂ a3)) (B.hcomp nat1 (B.id₂ a3))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hSpY]
  simp only [B.vcomp_assoc]
  rfl

/-- Step 1 of `yonedaCompNatRaw.pert` RHS: simplifies `(gpsCompR T z' z c k)` applied to
`yonedaCompNatBicat T z β α x` into `M_split_k` and `T.comp2NatR`. -/
private theorem yonedaCompNat_pert_step1_lem (T : GPSTricategory) {z' z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    let C := T.hom z c
    let B := T.hom z' c
    let P := gpsCompR T z' z c k
    let a1_z := T.assoc₂ g₂ f₂ x
    let a2_z := T.comp₂ (T.comp₂ β α) (T.id₂ x)
    let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b3_z := T.assoc₂ g₁ f₁ x
    let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k))
        (B.comp₁ (P.mapHom b1_z) (P.mapHom b2_z)) :=
      B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
    B.vcomp (B.hcomp (B.id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z))
      (B.vcomp (P.mapCompInv b1_z (C.comp₁ b2_z b3_z))
        (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x)) (P.mapCompHom a1_z a2_z))) =
    B.vcomp (B.assocHom (P.mapHom b1_z) (P.mapHom b2_z) (P.mapHom b3_z))
      (B.vcomp (B.hcomp M_split_k (B.id₂ (P.mapHom b3_z)))
        (T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
          (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
          ((T.assoc z a b c).toFun.natHom
            (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)))) := by
  let C := T.hom z c
  let B := T.hom z' c
  let P := gpsCompR T z' z c k
  let a1_z := T.assoc₂ g₂ f₂ x
  let a2_z := T.comp₂ (T.comp₂ β α) (T.id₂ x)
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3_z := T.assoc₂ g₁ f₁ x
  let sp_z := gpsComp2Split T β (T.comp₂ α (T.id₂ x))
  let nat_z := (T.assoc z a b c).toFun.natHom
    (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)
  have hYcb : yonedaCompNatBicat T z β α x =
      C.vcomp (C.assocHom b1_z b2_z b3_z) (C.vcomp (C.hcomp sp_z (C.id₂ b3_z)) nat_z) := rfl
  have hAssocInv :
      (T.hom z' c).vcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z))
        ((T.hom z' c).vcomp (P.mapCompInv b1_z (C.comp₁ b2_z b3_z))
          (P.mapHom2 (C.assocHom b1_z b2_z b3_z))) =
      (T.hom z' c).vcomp ((T.hom z' c).assocHom (P.mapHom b1_z) (P.mapHom b2_z) (P.mapHom b3_z))
        ((T.hom z' c).vcomp ((T.hom z' c).hcomp (P.mapCompInv b1_z b2_z) ((T.hom z' c).id₂ (P.mapHom b3_z)))
          (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z)) := by
    have hA := P.map_assoc b1_z b2_z b3_z
    have h1 := congrArg (fun m => (T.hom z' c).vcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z))
      ((T.hom z' c).vcomp (P.mapCompInv b1_z (C.comp₁ b2_z b3_z))
        ((T.hom z' c).vcomp m ((T.hom z' c).vcomp ((T.hom z' c).hcomp (P.mapCompInv b1_z b2_z) ((T.hom z' c).id₂ (P.mapHom b3_z)))
          (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z))))) hA
    simp only [(T.hom z' c).vcomp_assoc] at h1
    rw [← (T.hom z' c).vcomp_assoc (P.mapCompInv b1_z (C.comp₁ b2_z b3_z)) (P.mapCompHom b1_z (C.comp₁ b2_z b3_z)),
        P.mapComp_inv_hom, (T.hom z' c).id_vcomp,
        ← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z))
          ((T.hom z' c).hcomp ((T.hom z' c).id₂ (P.mapHom b1_z)) (P.mapCompHom b2_z b3_z)),
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp, P.mapComp_inv_hom, (T.hom z' c).hcomp_id, (T.hom z' c).id_vcomp] at h1
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp (P.mapCompHom b1_z b2_z) ((T.hom z' c).id₂ (P.mapHom b3_z)))
          ((T.hom z' c).hcomp (P.mapCompInv b1_z b2_z) ((T.hom z' c).id₂ (P.mapHom b3_z))),
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp, P.mapComp_hom_inv, (T.hom z' c).hcomp_id, (T.hom z' c).id_vcomp,
        P.mapComp_hom_inv, (T.hom z' c).vcomp_id] at h1
    exact h1
  have hNatInv :
      (T.hom z' c).vcomp (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z) (P.mapHom2 (C.hcomp sp_z (C.id₂ b3_z))) =
      (T.hom z' c).vcomp ((T.hom z' c).hcomp (P.mapHom2 sp_z) ((T.hom z' c).id₂ (P.mapHom b3_z)))
        (P.mapCompInv (T.comp₂ β (T.comp₂ α (T.id₂ x))) b3_z) := by
    have hN := P.mapComp_natural sp_z (C.id₂ b3_z)
    rw [P.map_id₂] at hN
    have h1 := congrArg (fun m => (T.hom z' c).vcomp (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z)
      ((T.hom z' c).vcomp m (P.mapCompInv (T.comp₂ β (T.comp₂ α (T.id₂ x))) b3_z))) hN
    simp only [(T.hom z' c).vcomp_assoc] at h1
    rw [P.mapComp_hom_inv, (T.hom z' c).vcomp_id,
        ← (T.hom z' c).vcomp_assoc (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z) (P.mapCompHom (C.comp₁ b1_z b2_z) b3_z),
        P.mapComp_inv_hom, (T.hom z' c).id_vcomp] at h1
    exact h1
  have hComp2R :
      (T.hom z' c).vcomp (P.mapCompInv (T.comp₂ β (T.comp₂ α (T.id₂ x))) b3_z)
        ((T.hom z' c).vcomp (P.mapHom2 nat_z) (P.mapCompHom a1_z a2_z)) =
      T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
        (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k) nat_z := by
    dsimp only [P, gpsCompR, Pseudofunctor.comp, Pseudofunctor.fixRight, GPSTricategoryData.comp2NatR,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, B]
    simp only [(T.hom z' c).vcomp_assoc]
    apply congrArg ((T.hom z' c).vcomp _)
    rw [← (T.hom z' c).vcomp_assoc, ← (T.hom z' c).vcomp_assoc,
        ← (T.comp z' z c).map_vcomp, ← (T.comp z' z c).map_vcomp]
    apply congrArg (fun m => (T.hom z' c).vcomp ((T.comp z' z c).mapHom2 m) _)
    apply Prod.ext
    · dsimp only [Bicategory.prod]
      rw [C.id_vcomp, C.vcomp_id]
    · dsimp only [Bicategory.prod]
      rw [(T.hom z' z).vcomp_id, (T.hom z' z).leftUnitor_inv_hom,
          (T.hom z' z).leftUnitor_id_eq_rightUnitor_id, (T.hom z' z).rightUnitor_inv_hom]
  show B.vcomp (B.hcomp (B.id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z))
      (B.vcomp (P.mapCompInv b1_z (C.comp₁ b2_z b3_z))
        (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x)) (P.mapCompHom a1_z a2_z))) = _
  dsimp only [B]
  rw [hYcb, P.map_vcomp, P.map_vcomp]
  simp only [(T.hom z' c).vcomp_assoc]
  rw [← (T.hom z' c).vcomp_assoc (P.mapCompInv b1_z (C.comp₁ b2_z b3_z)),
      ← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ (P.mapHom b1_z)) (P.mapCompInv b2_z b3_z)),
      hAssocInv]
  simp only [(T.hom z' c).vcomp_assoc]
  apply congrArg ((T.hom z' c).vcomp ((T.hom z' c).assocHom (P.mapHom b1_z) (P.mapHom b2_z) (P.mapHom b3_z)))
  rw [← (T.hom z' c).vcomp_assoc (P.mapCompInv (C.comp₁ b1_z b2_z) b3_z), hNatInv]
  simp only [(T.hom z' c).vcomp_assoc]
  rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp (P.mapCompInv b1_z b2_z) ((T.hom z' c).id₂ (P.mapHom b3_z))),
      (T.hom z' c).interchange, (T.hom z' c).id_vcomp, hComp2R]
  rfl

/-- Square A of `yonedaCompNatRaw.pert` RHS: combines `M_split_k`, `y2NatMod β k (f₂ • x)`,
and `((y₁ g₁).nat k).natHom (α ⊗ id x)` via `(T.assoc z' z b c).toFun.nat_comp` and `nat_naturality`. -/
private theorem yonedaCompNat_pert_sqA_lem (T : GPSTricategory) {z' z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    let B := T.hom z' c
    let P := gpsCompR T z' z c k
    let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
    let b2_k := T.comp₂ b2_z (T.id₂ k)
    let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
    let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
    let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
    let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
    let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k))
        (B.comp₁ (P.mapHom b1_z) (P.mapHom b2_z)) :=
      B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
    B.vcomp (B.assocHom b1_fxk b2_k' g_2'')
      (B.vcomp (B.hcomp (gpsComp2Split T β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))) (B.id₂ g_2''))
        ((T.assoc z' z b c).toFun.natHom
          (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₂, T.comp₁ f₂ x), k))
          ((β, T.comp₂ α (T.id₂ x)), T.id₂ k))) =
    B.vcomp (B.hcomp (B.id₂ b1_fxk)
        ((T.assoc z' z b c).toFun.natHom
          (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
          ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)))
      (B.vcomp (B.assocHom b1_fxk g_2' b2_k)
        (B.vcomp (B.hcomp ((y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)) (B.id₂ b2_k))
          (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
            (B.hcomp (B.id₂ g_2) M_split_k)))) := by
  let B := T.hom z' c
  let P := gpsCompR T z' z c k
  let Q := ((T.hom b c).prod (T.hom z b)).prod (T.hom z' z)
  let A := (T.assoc z' z b c).toFun
  let S := (T.comp z' z c).comp ((T.comp z b c).prod (Pseudofunctor.id (T.hom z' z)))
  let R := (T.comp z' b c).comp (((Pseudofunctor.id (T.hom b c)).prod (T.comp z' z b)).comp
    (Pseudofunctor.prodAssoc (T.hom b c) (T.hom z b) (T.hom z' z)))
  let q1 : Q.Hom ((g₁, T.comp₁ f₁ x), k) ((g₁, T.comp₁ f₂ x), k) :=
    ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let q2 : Q.Hom ((g₁, T.comp₁ f₂ x), k) ((g₂, T.comp₁ f₂ x), k) :=
    ((β, T.id₂ (T.comp₁ f₂ x)), T.id₂ k)
  let q : Q.Hom ((g₁, T.comp₁ f₁ x), k) ((g₂, T.comp₁ f₂ x), k) :=
    ((β, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let ν : Q.Hom2 q (Q.comp₁ q2 q1) :=
    (((T.hom b c).rightUnitorInv β, (T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))),
     (T.hom z' z).leftUnitorInv (T.id₂ k))
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b1_raw := T.comp₂ β (T.comp₂ (T.id₂ (T.comp₁ f₂ x)) (T.id₂ k))
  let b2_k := T.comp₂ b2_z (T.id₂ k)
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
  let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
  let mIdInv_b : B.Hom2 b1_raw b1_fxk :=
    (T.comp z' b c).mapHom2
      (a := (g₁, T.comp₁ (T.comp₁ f₂ x) k)) (b := (g₂, T.comp₁ (T.comp₁ f₂ x) k))
      ((T.hom b c).id₂ β, (T.comp z' z b).mapIdInv (T.comp₁ f₂ x, k))
  have hS :
      B.vcomp (S.mapCompInv q2 q1) (S.mapHom2 ν) =
      B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x)))) := by
    dsimp only [S, P, gpsCompR, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
      Pseudofunctor.fixRight, gpsComp2Split, GPSTricategoryData.comp₃, B]
    simp only [(T.hom z' c).vcomp_assoc]
    apply congrArg ((T.hom z' c).vcomp _)
    rw [← (T.comp z' z c).map_vcomp, ← (T.comp z' z c).map_vcomp]
    apply congrArg (T.comp z' z c).mapHom2
    apply Prod.ext
    · dsimp only [Bicategory.prod]
      rw [(T.hom z c).id_vcomp]
    · dsimp only [Bicategory.prod]
      rw [(T.hom z' z).id_vcomp, (T.hom z' z).vcomp_id]
  have hR :
      B.vcomp (B.hcomp mIdInv_b (B.id₂ b2_k'))
        (B.vcomp (R.mapCompInv q2 q1) (R.mapHom2 ν)) =
      gpsComp2Split T β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) := by
    have hLU :
        (T.hom z' b).vcomp
          ((T.hom z' b).hcomp ((T.comp z' z b).mapIdInv (T.comp₁ f₂ x, k))
            ((T.hom z' b).id₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
          ((T.hom z' b).vcomp
            ((T.comp z' z b).mapCompInv
              (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k)) (c := (T.comp₁ f₂ x, k))
              (T.id₂ (T.comp₁ f₂ x), T.id₂ k) (T.comp₂ α (T.id₂ x), T.id₂ k))
            ((T.comp z' z b).mapHom2
              (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k))
              ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x)),
               (T.hom z' z).leftUnitorInv (T.id₂ k)))) =
        (T.hom z' b).leftUnitorInv (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) := by
      let D := T.hom z' b
      let G := T.comp z' z b
      let hL := G.map_leftUnitor
        (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k)) (T.comp₂ α (T.id₂ x), T.id₂ k)
      have h1 := congrArg (fun m =>
        D.vcomp (D.hcomp (G.mapIdInv (T.comp₁ f₂ x, k)) (D.id₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
          (D.vcomp (G.mapCompInv (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k)) (c := (T.comp₁ f₂ x, k))
              (T.id₂ (T.comp₁ f₂ x), T.id₂ k) (T.comp₂ α (T.id₂ x), T.id₂ k))
            (D.vcomp (G.mapHom2 (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k))
                ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x)), (T.hom z' z).leftUnitorInv (T.id₂ k)))
              (D.vcomp m (D.leftUnitorInv (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))))) hL
      rw [D.leftUnitor_hom_inv, D.vcomp_id] at h1
      let Pzk := (T.hom z b).prod (T.hom z' z)
      let luI : Pzk.Hom2 (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k))
          (T.comp₂ α (T.id₂ x), T.id₂ k)
          (Pzk.comp₁ (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k)) (c := (T.comp₁ f₂ x, k))
            (T.id₂ (T.comp₁ f₂ x), T.id₂ k) (T.comp₂ α (T.id₂ x), T.id₂ k)) :=
        ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x)), (T.hom z' z).leftUnitorInv (T.id₂ k))
      let luH : Pzk.Hom2 (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k))
          (Pzk.comp₁ (a := (T.comp₁ f₁ x, k)) (b := (T.comp₁ f₂ x, k)) (c := (T.comp₁ f₂ x, k))
            (T.id₂ (T.comp₁ f₂ x), T.id₂ k) (T.comp₂ α (T.id₂ x), T.id₂ k))
          (T.comp₂ α (T.id₂ x), T.id₂ k) :=
        ((T.hom z b).leftUnitorHom (T.comp₂ α (T.id₂ x)), (T.hom z' z).leftUnitorHom (T.id₂ k))
      have hP : Pzk.vcomp luI luH = Pzk.id₂ _ :=
        Prod.ext ((T.hom z b).leftUnitor_inv_hom _) ((T.hom z' z).leftUnitor_inv_hom _)
      have hInv2 : G.mapHom2 (Pzk.vcomp luI luH) = (T.hom z' b).id₂ _ := by rw [hP, G.map_id₂]
      dsimp only [D] at h1
      simp only [(T.hom z' b).vcomp_assoc] at h1
      rw [← (T.hom z' b).vcomp_assoc (G.mapHom2 luI) (G.mapHom2 luH), ← G.map_vcomp, hInv2, (T.hom z' b).id_vcomp,
          ← (T.hom z' b).vcomp_assoc (G.mapCompInv _ _) (G.mapCompHom _ _), G.mapComp_inv_hom, (T.hom z' b).id_vcomp,
          ← (T.hom z' b).vcomp_assoc ((T.hom z' b).hcomp (G.mapIdInv _) _) ((T.hom z' b).hcomp (G.mapIdHom _) _),
          (T.hom z' b).interchange, (T.hom z' b).id_vcomp, G.mapId_inv_hom, (T.hom z' b).hcomp_id,
          (T.hom z' b).id_vcomp] at h1
      exact h1.symm
    let Pbc := (T.hom b c).prod (T.hom z' b)
    have hNat := (T.comp z' b c).mapComp_natural
      (a := (g₁, T.comp₁ (T.comp₁ f₁ x) k)) (b := (g₁, T.comp₁ (T.comp₁ f₂ x) k)) (c := (g₂, T.comp₁ (T.comp₁ f₂ x) k))
      (((T.hom b c).id₂ β, (T.comp z' z b).mapIdInv (T.comp₁ f₂ x, k)) :
        Pbc.Hom2 (β, T.comp₂ (T.id₂ (T.comp₁ f₂ x)) (T.id₂ k)) (β, T.id₂ (T.comp₁ (T.comp₁ f₂ x) k)))
      (Pbc.id₂ (T.id₂ g₁, T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)))
    dsimp only [Pbc, Bicategory.prod] at hNat
    rw [(T.comp z' b c).map_id₂] at hNat
    have hNatInv := congrArg (fun m => (T.hom z' c).vcomp
      ((T.comp z' b c).mapCompInv
        (a := (g₁, T.comp₁ (T.comp₁ f₁ x) k)) (b := (g₁, T.comp₁ (T.comp₁ f₂ x) k)) (c := (g₂, T.comp₁ (T.comp₁ f₂ x) k))
        (β, T.id₂ (T.comp₁ (T.comp₁ f₂ x) k)) (T.id₂ g₁, T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)))
      ((T.hom z' c).vcomp m
        ((T.comp z' b c).mapCompInv
          (a := (g₁, T.comp₁ (T.comp₁ f₁ x) k)) (b := (g₁, T.comp₁ (T.comp₁ f₂ x) k)) (c := (g₂, T.comp₁ (T.comp₁ f₂ x) k))
          (β, T.comp₂ (T.id₂ (T.comp₁ f₂ x)) (T.id₂ k)) (T.id₂ g₁, T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))) hNat
    simp only [(T.hom z' c).vcomp_assoc] at hNatInv
    rw [(T.comp z' b c).mapComp_hom_inv, (T.hom z' c).vcomp_id,
        ← (T.hom z' c).vcomp_assoc ((T.comp z' b c).mapCompInv _ _) ((T.comp z' b c).mapCompHom _ _),
        (T.comp z' b c).mapComp_inv_hom, (T.hom z' c).id_vcomp] at hNatInv
    dsimp only [R, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc,
      gpsComp2Split, GPSTricategoryData.comp₃, B]
    simp only [(T.hom z' c).vcomp_assoc]
    erw [← (T.hom z' c).vcomp_assoc (B.hcomp mIdInv_b (B.id₂ b2_k')), ← hNatInv]
    simp only [(T.hom z' c).vcomp_assoc]
    apply congrArg ((T.hom z' c).vcomp _)
    rw [← (T.comp z' b c).map_vcomp, ← (T.comp z' b c).map_vcomp]
    apply congrArg (T.comp z' b c).mapHom2
    apply Prod.ext
    · dsimp only [Bicategory.prod]
      simp only [(T.hom b c).hcomp_id, (T.hom b c).id_vcomp]
      rfl
    · dsimp only [Bicategory.prod]
      rw [(T.comp z' z b).map_id₂, (T.hom z' b).vcomp_id]
      exact hLU
  have hNat := A.nat_naturality ν
  have hComp :
      (T.hom z' c).vcomp (A.natHom (Q.comp₁ q2 q1)) ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_2) (S.mapCompHom q2 q1)) =
      (T.hom z' c).vcomp ((T.hom z' c).hcomp (R.mapCompHom q2 q1) ((T.hom z' c).id₂ g_2''))
        ((T.hom z' c).vcomp ((T.hom z' c).assocInv b1_raw b2_k' g_2'')
          ((T.hom z' c).vcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ b1_raw) (A.natHom q1))
            ((T.hom z' c).vcomp ((T.hom z' c).assocHom b1_raw g_2' b2_k)
              ((T.hom z' c).vcomp ((T.hom z' c).hcomp (A.natHom q2) ((T.hom z' c).id₂ b2_k))
                ((T.hom z' c).assocInv g_2 (T.comp₂ b1_z (T.id₂ k)) b2_k))))) := A.nat_comp q2 q1
  have hCore :
      B.vcomp (B.assocHom b1_raw b2_k' g_2'')
        (B.vcomp (B.hcomp (B.vcomp (R.mapCompInv q2 q1) (R.mapHom2 ν)) (B.id₂ g_2'')) (A.natHom q)) =
      B.vcomp (B.hcomp (B.id₂ b1_raw) (A.natHom q1))
        (B.vcomp (B.assocHom b1_raw g_2' b2_k)
          (B.vcomp (B.hcomp (A.natHom q2) (B.id₂ b2_k))
            (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
              (B.hcomp (B.id₂ g_2) (B.vcomp (S.mapCompInv q2 q1) (S.mapHom2 ν)))))) := by
    have h1 := congrArg (fun m => B.vcomp (B.hcomp (R.mapCompInv q2 q1) (B.id₂ g_2'')) m) hNat
    rw [← B.vcomp_assoc (B.hcomp (R.mapCompInv q2 q1) (B.id₂ g_2'')), B.interchange, B.id_vcomp] at h1
    have h2 := congrArg (fun m => (T.hom z' c).vcomp ((T.hom z' c).assocHom b1_raw b2_k' g_2'')
      ((T.hom z' c).vcomp ((T.hom z' c).hcomp (R.mapCompInv q2 q1) ((T.hom z' c).id₂ g_2''))
        ((T.hom z' c).vcomp m ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_2) (S.mapCompInv q2 q1))))) hComp
    simp only [(T.hom z' c).vcomp_assoc] at h2
    rw [(T.hom z' c).interchange ((T.hom z' c).id₂ g_2) ((T.hom z' c).id₂ g_2) (S.mapCompHom q2 q1) (S.mapCompInv q2 q1),
        (T.hom z' c).id_vcomp, S.mapComp_hom_inv, (T.hom z' c).hcomp_id, (T.hom z' c).vcomp_id] at h2
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp (R.mapCompInv q2 q1) ((T.hom z' c).id₂ g_2''))
          ((T.hom z' c).hcomp (R.mapCompHom q2 q1) ((T.hom z' c).id₂ g_2'')),
        (T.hom z' c).interchange (R.mapCompInv q2 q1) (R.mapCompHom q2 q1) ((T.hom z' c).id₂ g_2'') ((T.hom z' c).id₂ g_2''),
        (T.hom z' c).id_vcomp, R.mapComp_inv_hom, (T.hom z' c).hcomp_id, (T.hom z' c).id_vcomp,
        ← (T.hom z' c).vcomp_assoc ((T.hom z' c).assocHom b1_raw b2_k' g_2'') ((T.hom z' c).assocInv b1_raw b2_k' g_2''),
        (T.hom z' c).assoc_hom_inv, (T.hom z' c).id_vcomp] at h2
    have h3 := congrArg (fun m => (T.hom z' c).vcomp m ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_2) (S.mapHom2 ν))) h2
    simp only [(T.hom z' c).vcomp_assoc] at h3
    rw [(T.hom z' c).interchange ((T.hom z' c).id₂ g_2) ((T.hom z' c).id₂ g_2) (S.mapCompInv q2 q1) (S.mapHom2 ν),
        (T.hom z' c).id_vcomp] at h3
    exact (congrArg (B.vcomp (B.assocHom b1_raw b2_k' g_2'')) h1).trans h3
  have hy2b : (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x) =
      B.vcomp (B.hcomp mIdInv_b (B.id₂ g_2')) (A.natHom q2) := rfl
  have hPush := congrArg (fun m =>
    B.vcomp (B.hcomp mIdInv_b (B.id₂ (B.comp₁ b2_k' g_2''))) m) hCore
  have hA1 := B.assoc_natural mIdInv_b (B.id₂ b2_k') (B.id₂ g_2'')
  rw [B.hcomp_id] at hA1
  rw [← B.vcomp_assoc (B.hcomp mIdInv_b _), hA1, B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.hcomp mIdInv_b (B.id₂ b2_k')) (B.id₂ g_2'')),
      B.interchange, B.id_vcomp] at hPush
  have hRHS_eq :
      B.vcomp (B.hcomp mIdInv_b (B.id₂ (B.comp₁ b2_k' g_2'')))
        (B.vcomp (B.hcomp (B.id₂ b1_raw) (A.natHom q1))
          (B.vcomp (B.assocHom b1_raw g_2' b2_k)
            (B.vcomp (B.hcomp (A.natHom q2) (B.id₂ b2_k))
              (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
                (B.hcomp (B.id₂ g_2) (B.vcomp (S.mapCompInv q2 q1) (S.mapHom2 ν))))))) =
      B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1))
        (B.vcomp (B.assocHom b1_fxk g_2' b2_k)
          (B.vcomp (B.hcomp (B.vcomp (B.hcomp mIdInv_b (B.id₂ g_2')) (A.natHom q2)) (B.id₂ b2_k))
            (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
              (B.hcomp (B.id₂ g_2) (B.vcomp (S.mapCompInv q2 q1) (S.mapHom2 ν)))))) := by
    have hSw :
        B.vcomp (B.hcomp mIdInv_b (B.id₂ (B.comp₁ b2_k' g_2''))) (B.hcomp (B.id₂ b1_raw) (A.natHom q1)) =
        B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1)) (B.hcomp mIdInv_b (B.id₂ (B.comp₁ g_2' b2_k))) := by
      rw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]
    rw [← B.vcomp_assoc (B.hcomp mIdInv_b _), hSw, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1)))
    have hA2 := B.assoc_natural mIdInv_b (B.id₂ g_2') (B.id₂ b2_k)
    rw [B.hcomp_id] at hA2
    rw [← B.vcomp_assoc (B.hcomp mIdInv_b _), hA2, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocHom b1_fxk g_2' b2_k))
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp mIdInv_b (B.id₂ g_2')) (B.id₂ b2_k)),
        B.interchange, B.id_vcomp]
  have hAll := hPush.trans hRHS_eq
  have hL : B.vcomp (B.assocHom b1_fxk b2_k' g_2'')
      (B.vcomp (B.hcomp (gpsComp2Split T β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))) (B.id₂ g_2'')) (A.natHom q)) =
      B.vcomp (B.assocHom b1_fxk b2_k' g_2'')
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp mIdInv_b (B.id₂ b2_k'))
          (B.vcomp (R.mapCompInv q2 q1) (R.mapHom2 ν))) (B.id₂ g_2'')) (A.natHom q)) :=
    congrArg (fun m => B.vcomp (B.assocHom b1_fxk b2_k' g_2'')
      (B.vcomp (B.hcomp m (B.id₂ g_2'')) (A.natHom q))) hR.symm
  have hRr : B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1))
      (B.vcomp (B.assocHom b1_fxk g_2' b2_k)
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp mIdInv_b (B.id₂ g_2')) (A.natHom q2)) (B.id₂ b2_k))
          (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
            (B.hcomp (B.id₂ g_2) (B.vcomp (S.mapCompInv q2 q1) (S.mapHom2 ν)))))) =
      B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1))
        (B.vcomp (B.assocHom b1_fxk g_2' b2_k)
          (B.vcomp (B.hcomp ((y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)) (B.id₂ b2_k))
            (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k)
              (B.hcomp (B.id₂ g_2)
                (B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))))))) :=
    congrArg (fun m => B.vcomp (B.hcomp (B.id₂ b1_fxk) (A.natHom q1))
      (B.vcomp (B.assocHom b1_fxk g_2' b2_k)
        (B.vcomp (B.hcomp ((y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)) (B.id₂ b2_k))
          (B.vcomp (B.assocInv g_2 (P.mapHom b1_z) b2_k) (B.hcomp (B.id₂ g_2) m))))) hS
  exact hL.trans (hAll.trans hRr)

/-- Square B of `yonedaCompNatRaw.pert` RHS: combines `gpsComp2Split`, `(gpsCompL₂ β).natInv`,
and `T.comp2NatL (y2NatMod α k x)` into `M_u3Inv` and `T.comp2NatL (assoc.natHom ((α, id x), id k))`. -/
private theorem yonedaCompNat_pert_sqB_lem (T : GPSTricategory) {z' z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    let B := T.hom z' c
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
    let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
    let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
    let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
    let M_u3Inv : B.Hom2 (T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))) (B.comp₁ b1 b2) :=
      B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
        (T.comp₃ ((T.hom b c).id₂ β)
          (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
    let φ_B := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) β
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
      ((T.assoc z' z a b).toFun.natHom
        (a := ((f₁, x), k)) (b := ((f₂, x), k)) ((α, T.id₂ x), T.id₂ k))
    let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
      ((y2NatMod T z' z a b α k).app x)
    B.vcomp (B.assocHom b1 b2 g_1'')
      (B.vcomp (B.hcomp M_u3Inv (B.id₂ g_1'')) φ_B) =
    B.vcomp (B.hcomp (B.id₂ b1) ψ_y2a)
      (B.vcomp (B.assocHom b1 g_1' b2_k')
        (B.vcomp (B.hcomp ((gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)) (B.id₂ b2_k'))
          (B.vcomp (B.assocInv g_1 b1_fxk b2_k')
            (B.hcomp (B.id₂ g_1) (gpsComp2Split T β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))))) := by
  let B := T.hom z' c
  let P := (T.hom b c).prod (T.hom z' b)
  let F := T.comp z' b c
  let D := T.hom z' b
  let C := T.hom b c
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
  let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let s := T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)
  let s' := T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))
  let s'' := T.comp₂ α (T.id₂ (T.comp₁ x k))
  let u := T.assoc₂ f₂ x k
  let t := T.assoc₂ f₁ x k
  let e1 : P.Hom (g₁, T.comp₁ f₂ (T.comp₁ x k)) (g₂, T.comp₁ f₂ (T.comp₁ x k)) :=
    (β, T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let e2 : P.Hom (g₁, T.comp₁ f₁ (T.comp₁ x k)) (g₁, T.comp₁ f₂ (T.comp₁ x k)) :=
    (T.id₂ g₁, s'')
  let e3 : P.Hom (g₁, T.comp₁ (T.comp₁ f₁ x) k) (g₁, T.comp₁ f₁ (T.comp₁ x k)) :=
    (T.id₂ g₁, t)
  let d2 : P.Hom (g₁, T.comp₁ (T.comp₁ f₂ x) k) (g₁, T.comp₁ f₂ (T.comp₁ x k)) :=
    (T.id₂ g₁, u)
  let d3 : P.Hom (g₁, T.comp₁ (T.comp₁ f₁ x) k) (g₁, T.comp₁ (T.comp₁ f₂ x) k) :=
    (T.id₂ g₁, s)
  let f1 : P.Hom (g₂, T.comp₁ (T.comp₁ f₂ x) k) (g₂, T.comp₁ f₂ (T.comp₁ x k)) :=
    (T.id₂ g₂, u)
  let f2 : P.Hom (g₁, T.comp₁ (T.comp₁ f₂ x) k) (g₂, T.comp₁ (T.comp₁ f₂ x) k) :=
    (β, T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let h3L := B.vcomp
    (F.mapCompHom e1 (P.comp₁ e2 e3))
    (B.hcomp (B.id₂ b1) (F.mapCompHom e2 e3))
  suffices hMain :
      B.vcomp h3L
        (B.vcomp (B.assocHom b1 b2 g_1'')
          (B.vcomp (B.hcomp
            (B.vcomp (gpsComp2Split T β s'')
              (T.comp₃ (C.id₂ β) (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k)))))
            (B.id₂ g_1''))
            (T.comp2NatL t u β s s'
              ((T.assoc z' z a b).toFun.natHom (a := ((f₁, x), k)) (b := ((f₂, x), k)) ((α, T.id₂ x), T.id₂ k))))) =
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ b1)
            (T.comp2NatL t u (T.id₂ g₁) s s'' ((y2NatMod T z' z a b α k).app x)))
          (B.vcomp (B.assocHom b1 g_1' b2_k')
            (B.vcomp (B.hcomp ((gpsCompL₂ T z' b c β).natInv u) (B.id₂ b2_k'))
              (B.vcomp (B.assocInv g_1 b1_fxk b2_k')
                (B.hcomp (B.id₂ g_1) (gpsComp2Split T β s)))))) by
    let h3LInv := B.vcomp
      (B.hcomp (B.id₂ b1) (F.mapCompInv e2 e3))
      (F.mapCompInv e1 (P.comp₁ e2 e3))
    have hInv : B.vcomp h3LInv h3L = B.id₂ _ := by
      dsimp only [h3LInv, h3L]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (F.mapCompInv _ _), F.mapComp_inv_hom, B.id_vcomp,
          B.interchange, B.id_vcomp, F.mapComp_inv_hom, B.hcomp_id]
    have h1 := congrArg (fun m => B.vcomp h3LInv m) hMain
    rw [← B.vcomp_assoc h3LInv h3L, ← B.vcomp_assoc h3LInv h3L, hInv, B.id_vcomp, B.id_vcomp] at h1
    exact h1
  let nat_a := (T.assoc z' z a b).toFun.natHom (a := ((f₁, x), k)) (b := ((f₂, x), k)) ((α, T.id₂ x), T.id₂ k)
  let mIdInv_a : D.Hom2 s' s'' :=
    T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))
  let bs : P.Hom (g₁, T.comp₁ (T.comp₁ f₁ x) k) (g₂, T.comp₁ (T.comp₁ f₂ x) k) := (β, s)
  let targetM : P.Hom2 (P.comp₁ f1 bs) (P.comp₁ e1 (P.comp₁ e2 e3)) :=
    (C.vcomp (C.assocHom β (C.id₁ g₁) (C.id₁ g₁))
       (C.vcomp (C.hcomp (C.rightUnitorInv β) (C.id₂ (C.id₁ g₁)))
         (C.vcomp (C.rightUnitorInv β) (C.leftUnitorHom β))),
     D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))))
         (D.vcomp (D.hcomp mIdInv_a (D.id₂ t)) nat_a))
       (D.leftUnitorInv (D.comp₁ u s)))
  have hLHS :
      B.vcomp h3L
        (B.vcomp (B.assocHom b1 b2 g_1'')
          (B.vcomp (B.hcomp (B.vcomp (gpsComp2Split T β s'') (T.comp₃ (C.id₂ β) mIdInv_a)) (B.id₂ g_1''))
            (T.comp2NatL t u β s s' nat_a))) =
      B.vcomp (F.mapHom2 targetM) (F.mapCompHom f1 bs) := by
    have hA1 : B.vcomp h3L (B.assocHom b1 b2 g_1'') =
        B.vcomp (F.mapHom2 (P.assocHom e1 e2 e3))
          (B.vcomp (F.mapCompHom (P.comp₁ e1 e2) e3)
            (B.hcomp (F.mapCompHom e1 e2) (B.id₂ g_1''))) := by
      dsimp only [h3L]; rw [B.vcomp_assoc]; exact (F.map_assoc e1 e2 e3).symm
    rw [← B.vcomp_assoc h3L, hA1]
    simp only [B.vcomp_assoc]
    have hSpCancel :
        B.vcomp (B.hcomp (F.mapCompHom e1 e2) (B.id₂ g_1''))
          (B.hcomp (B.vcomp (gpsComp2Split T β s'') (T.comp₃ (C.id₂ β) mIdInv_a)) (B.id₂ g_1'')) =
        B.hcomp (F.mapHom2 ((C.rightUnitorInv β, D.vcomp (D.leftUnitorInv s'') mIdInv_a) :
            P.Hom2 (β, s') (P.comp₁ e1 e2))) (B.id₂ g_1'') := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp m (B.id₂ g_1''))
      dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, e1, e2]
      rw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z' b c).mapComp_hom_inv, B.id_vcomp,
          ← (T.comp z' b c).map_vcomp]
      apply congrArg (T.comp z' b c).mapHom2
      apply Prod.ext
      · dsimp only [P, Bicategory.prod]; rw [C.vcomp_id]
      · dsimp only [P, Bicategory.prod]
    rw [← B.vcomp_assoc (B.hcomp (F.mapCompHom e1 e2) (B.id₂ g_1'')), hSpCancel]
    let bs' : P.Hom (g₁, T.comp₁ f₁ (T.comp₁ x k)) (g₂, T.comp₁ f₂ (T.comp₁ x k)) := (β, s')
    have hNat1 := (F.mapComp_natural
      ((C.rightUnitorInv β, D.vcomp (D.leftUnitorInv s'') mIdInv_a) : P.Hom2 bs' (P.comp₁ e1 e2))
      (P.id₂ e3)).symm
    rw [F.map_id₂] at hNat1
    rw [← B.vcomp_assoc (F.mapCompHom (P.comp₁ e1 e2) e3), hNat1, B.vcomp_assoc]
    dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, F, B]
    rw [← (T.hom z' c).vcomp_assoc ((T.comp z' b c).mapCompHom bs' e3),
        (T.comp z' b c).mapComp_hom_inv, (T.hom z' c).id_vcomp]
    simp only [← (T.hom z' c).vcomp_assoc, ← (T.comp z' b c).map_vcomp]
    refine congrArg (fun m => (T.hom z' c).vcomp ((T.comp z' b c).mapHom2 m) _) ?_
    apply Prod.ext
    · dsimp only [P, Bicategory.prod, targetM]
    · dsimp only [P, Bicategory.prod, targetM, e1, e2, e3]
      have h1 : D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) s'' t)
          (D.hcomp (D.vcomp (D.leftUnitorInv s'') mIdInv_a) (D.id₂ t)) =
          D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) (D.hcomp mIdInv_a (D.id₂ t)))
            (D.leftUnitorInv (D.comp₁ s' t)) := by
        have hLUc : D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) s'' t)
            (D.hcomp (D.leftUnitorInv s'') (D.id₂ t)) = D.leftUnitorInv (D.comp₁ s'' t) := by
          have h := (D.leftUnitor_comp s'' t).symm
          have hA := congrArg (fun w => D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) s'' t)
            (D.vcomp (D.hcomp (D.leftUnitorInv s'') (D.id₂ t)) (D.vcomp w (D.leftUnitorInv (D.comp₁ s'' t))))) h
          simp only [D.vcomp_assoc] at hA
          rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv s'') (D.id₂ t)), D.interchange, D.id_vcomp,
              D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
              ← D.vcomp_assoc (D.assocHom _ _ _), D.assoc_hom_inv, D.id_vcomp,
              D.leftUnitor_hom_inv, D.vcomp_id] at hA
          exact hA.symm
        have hSp : D.hcomp (D.vcomp (D.leftUnitorInv s'') mIdInv_a) (D.id₂ t) =
            D.vcomp (D.hcomp (D.leftUnitorInv s'') (D.id₂ t)) (D.hcomp mIdInv_a (D.id₂ t)) := by
          rw [D.interchange, D.id_vcomp]
        rw [hSp, ← D.vcomp_assoc, hLUc]
        have hN := D.leftUnitor_natural (D.hcomp mIdInv_a (D.id₂ t))
        have hN2 := congrArg (fun w => D.vcomp (D.leftUnitorInv (D.comp₁ s'' t))
          (D.vcomp w (D.leftUnitorInv (D.comp₁ s' t)))) hN
        simp only [D.vcomp_assoc] at hN2
        rw [D.leftUnitor_hom_inv, D.vcomp_id,
            ← D.vcomp_assoc (D.leftUnitorInv (D.comp₁ s'' t)), D.leftUnitor_inv_hom, D.id_vcomp] at hN2
        exact hN2
      have hN := D.leftUnitor_natural nat_a
      have hN2 := congrArg (fun w => D.vcomp (D.leftUnitorInv (D.comp₁ s' t))
        (D.vcomp w (D.leftUnitorInv (D.comp₁ u s)))) hN
      simp only [D.vcomp_assoc] at hN2
      rw [D.leftUnitor_hom_inv, D.vcomp_id,
          ← D.vcomp_assoc (D.leftUnitorInv (D.comp₁ s' t)), D.leftUnitor_inv_hom, D.id_vcomp] at hN2
      calc D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) s'' t)
            (D.vcomp (D.hcomp (D.vcomp (D.leftUnitorInv s'') mIdInv_a) (D.id₂ t)) nat_a)
        _ = D.vcomp (D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) s'' t)
              (D.hcomp (D.vcomp (D.leftUnitorInv s'') mIdInv_a) (D.id₂ t))) nat_a := (D.vcomp_assoc _ _ _).symm
        _ = D.vcomp (D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) (D.hcomp mIdInv_a (D.id₂ t)))
              (D.leftUnitorInv (D.comp₁ s' t))) nat_a := by rw [h1]
        _ = D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) (D.hcomp mIdInv_a (D.id₂ t)))
              (D.vcomp (D.leftUnitorInv (D.comp₁ s' t)) nat_a) := D.vcomp_assoc _ _ _
        _ = D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) (D.hcomp mIdInv_a (D.id₂ t)))
              (D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) nat_a) (D.leftUnitorInv (D.comp₁ u s))) := by rw [hN2]
        _ = D.vcomp (D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) (D.hcomp mIdInv_a (D.id₂ t)))
              (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k)))) nat_a)) (D.leftUnitorInv (D.comp₁ u s)) := (D.vcomp_assoc _ _ _).symm
        _ = D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))))
              (D.vcomp (D.hcomp mIdInv_a (D.id₂ t)) nat_a)) (D.leftUnitorInv (D.comp₁ u s)) := by rw [D.interchange, D.id_vcomp]
  have hRHS :
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ b1)
            (T.comp2NatL t u (T.id₂ g₁) s s'' ((y2NatMod T z' z a b α k).app x)))
          (B.vcomp (B.assocHom b1 g_1' b2_k')
            (B.vcomp (B.hcomp ((gpsCompL₂ T z' b c β).natInv u) (B.id₂ b2_k'))
              (B.vcomp (B.assocInv g_1 b1_fxk b2_k')
                (B.hcomp (B.id₂ g_1) (gpsComp2Split T β s)))))) =
      B.vcomp (F.mapHom2 targetM) (F.mapCompHom f1 bs) := by
    let y2a := (y2NatMod T z' z a b α k).app x
    let m1 : P.Hom2 (P.comp₁ d2 d3) (P.comp₁ e2 e3) :=
      (C.vcomp (C.rightUnitorInv (C.id₁ g₁)) (C.leftUnitorHom (C.id₁ g₁)), y2a)
    have hStep1 :
        B.vcomp (B.hcomp (B.id₂ b1) (F.mapCompHom e2 e3))
          (B.hcomp (B.id₂ b1) (T.comp2NatL t u (T.id₂ g₁) s s'' y2a)) =
        B.vcomp (B.hcomp (B.id₂ b1) (F.mapHom2 m1))
          (B.hcomp (B.id₂ b1) (F.mapCompHom d2 d3)) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp (B.id₂ b1) m)
      dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, F, m1]
      rw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z' b c).mapComp_hom_inv, B.id_vcomp]
    dsimp only [B] at hStep1
    dsimp only [h3L, B]
    simp only [(T.hom z' c).vcomp_assoc]
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ b1) (F.mapCompHom e2 e3)), hStep1,
        (T.hom z' c).vcomp_assoc]
    have hNat1 := (F.mapComp_natural (P.id₂ e1) m1).symm
    rw [F.map_id₂] at hNat1
    rw [← (T.hom z' c).vcomp_assoc (F.mapCompHom e1 (P.comp₁ e2 e3)), hNat1, (T.hom z' c).vcomp_assoc]
    have hA1 := (F.map_assoc e1 d2 d3).symm
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ b1) (F.mapCompHom d2 d3)),
        ← (T.hom z' c).vcomp_assoc (F.mapCompHom e1 (P.comp₁ d2 d3)), hA1]
    simp only [(T.hom z' c).vcomp_assoc]
    let m2 : P.Hom2 (P.comp₁ f1 f2) (P.comp₁ e1 d2) :=
      (C.vcomp (C.rightUnitorInv β) (C.leftUnitorHom β),
       D.vcomp (D.leftUnitorInv u) (D.rightUnitorHom u))
    have hStep2 :
        (T.hom z' c).vcomp ((T.hom z' c).hcomp (F.mapCompHom e1 d2) ((T.hom z' c).id₂ b2_k'))
          ((T.hom z' c).hcomp ((gpsCompL₂ T z' b c β).natInv u) ((T.hom z' c).id₂ b2_k')) =
        (T.hom z' c).vcomp ((T.hom z' c).hcomp (F.mapHom2 m2) ((T.hom z' c).id₂ b2_k'))
          ((T.hom z' c).hcomp (F.mapCompHom f1 f2) ((T.hom z' c).id₂ b2_k')) := by
      erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp m (B.id₂ b2_k'))
      dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, Pseudofunctor.fixLeft, F, m2, e1, d2, f1, f2]
      erw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z' b c).mapComp_hom_inv, B.id_vcomp]; rfl
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp (F.mapCompHom e1 d2) ((T.hom z' c).id₂ b2_k')),
        hStep2]
    change (T.hom z' c).vcomp (F.mapHom2 (P.hcomp (P.id₂ e1) m1))
      ((T.hom z' c).vcomp (F.mapHom2 (P.assocHom e1 d2 d3))
        ((T.hom z' c).vcomp (F.mapCompHom (P.comp₁ e1 d2) d3)
          ((T.hom z' c).vcomp
            ((T.hom z' c).vcomp ((T.hom z' c).hcomp (F.mapHom2 m2) ((T.hom z' c).id₂ b2_k'))
              ((T.hom z' c).hcomp (F.mapCompHom f1 f2) ((T.hom z' c).id₂ b2_k')))
            ((T.hom z' c).vcomp ((T.hom z' c).assocInv g_1 b1_fxk b2_k')
              ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) (gpsComp2Split T β s)))))) = _
    have hNat2 := (F.mapComp_natural m2 (P.id₂ d3)).symm
    rw [F.map_id₂] at hNat2
    simp only [(T.hom z' c).vcomp_assoc]
    rw [← (T.hom z' c).vcomp_assoc (F.mapCompHom (P.comp₁ e1 d2) d3), hNat2]
    simp only [(T.hom z' c).vcomp_assoc]
    have hA2 :
        (T.hom z' c).vcomp (F.mapCompHom (P.comp₁ f1 f2) d3)
          ((T.hom z' c).vcomp ((T.hom z' c).hcomp (F.mapCompHom f1 f2) ((T.hom z' c).id₂ b2_k')) ((T.hom z' c).assocInv g_1 b1_fxk b2_k')) =
        (T.hom z' c).vcomp (F.mapHom2 (P.assocInv f1 f2 d3))
          ((T.hom z' c).vcomp (F.mapCompHom f1 (P.comp₁ f2 d3))
            ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) (F.mapCompHom f2 d3))) := by
      have hA := F.map_assoc f1 f2 d3
      have h1 := congrArg (fun m => (T.hom z' c).vcomp (F.mapHom2 (P.assocInv f1 f2 d3))
        ((T.hom z' c).vcomp m ((T.hom z' c).assocInv g_1 b1_fxk b2_k'))) hA
      simp only [(T.hom z' c).vcomp_assoc] at h1
      rw [← (T.hom z' c).vcomp_assoc (F.mapHom2 (P.assocInv f1 f2 d3)), ← F.map_vcomp, P.assoc_inv_hom,
          F.map_id₂, (T.hom z' c).id_vcomp, (T.hom z' c).assoc_hom_inv, (T.hom z' c).vcomp_id] at h1
      exact h1
    erw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp (F.mapCompHom f1 f2) ((T.hom z' c).id₂ b2_k')),
        ← (T.hom z' c).vcomp_assoc (F.mapCompHom (P.comp₁ f1 f2) d3), hA2]
    simp only [(T.hom z' c).vcomp_assoc]
    let m3 : P.Hom2 bs (P.comp₁ f2 d3) := (C.rightUnitorInv β, D.leftUnitorInv s)
    have hStep3 :
        (T.hom z' c).vcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) (F.mapCompHom f2 d3))
          ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) (gpsComp2Split T β s)) =
        (T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) (F.mapHom2 m3) := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp (B.id₂ g_1) m)
      dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, m3, f2, d3]
      rw [← B.vcomp_assoc, (T.comp z' b c).mapComp_hom_inv, B.id_vcomp]
    erw [hStep3]
    have hNat3 := (F.mapComp_natural (P.id₂ f1) m3).symm
    rw [F.map_id₂] at hNat3
    erw [hNat3]
    erw [← (T.hom z' c).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z' c).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z' c).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z' c).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp]
    refine congrArg (fun m => (T.hom z' c).vcomp (F.mapHom2 m) _) ?_
    apply Prod.ext
    · dsimp only [P, Bicategory.prod, targetM, m1, m2, m3, e1, e2, e3, d2, d3, f1, f2]
      have hMid : C.vcomp (C.rightUnitorInv (C.id₁ g₁)) (C.leftUnitorHom (C.id₁ g₁)) =
          C.id₂ (C.comp₁ (C.id₁ g₁) (C.id₁ g₁)) := by
        rw [C.leftUnitor_id_eq_rightUnitor_id, C.rightUnitor_inv_hom]
      erw [hMid, C.hcomp_id, C.id_vcomp]
      simp only [(T.hom b c).vcomp_assoc]
      apply congrArg (C.vcomp (C.assocHom β (C.id₁ g₁) (C.id₁ g₁)))
      have hSp : C.hcomp (C.vcomp (C.rightUnitorInv β) (C.leftUnitorHom β)) (C.id₂ (C.id₁ g₁)) =
          C.vcomp (C.hcomp (C.rightUnitorInv β) (C.id₂ (C.id₁ g₁)))
            (C.hcomp (C.leftUnitorHom β) (C.id₂ (C.id₁ g₁))) := by
        rw [C.interchange, C.id_vcomp]
      erw [hSp, C.vcomp_assoc]
      apply congrArg (C.vcomp (C.hcomp (C.rightUnitorInv β) (C.id₂ (C.id₁ g₁))))
      erw [← C.vcomp_assoc, (C.leftUnitor_comp β (C.id₁ g₁)).symm]
      exact (C.leftUnitor_natural (C.rightUnitorInv β)).symm
    · dsimp only [P, Bicategory.prod, targetM, m1, m2, m3, e1, e2, e3, d2, d3, f1, f2]
      have hy2a : y2a = D.vcomp (D.hcomp mIdInv_a (D.id₂ t)) nat_a := rfl
      rw [hy2a]
      have hTail :
          D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) u s)
            (D.vcomp (D.hcomp (D.vcomp (D.leftUnitorInv u) (D.rightUnitorHom u)) (D.id₂ s))
              (D.vcomp (D.assocInv u (D.id₁ (T.comp₁ (T.comp₁ f₂ x) k)) s)
                (D.hcomp (D.id₂ u) (D.leftUnitorInv s)))) =
          D.leftUnitorInv (D.comp₁ u s) := by
        rw [bicat_triangle_inv_coh D u s, D.interchange, D.id_vcomp, D.vcomp_assoc,
            D.rightUnitor_hom_inv, D.vcomp_id]
        have h := (D.leftUnitor_comp u s).symm
        have hA := congrArg (fun w => D.vcomp (D.assocHom (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))) u s)
          (D.vcomp (D.hcomp (D.leftUnitorInv u) (D.id₂ s)) (D.vcomp w (D.leftUnitorInv (D.comp₁ u s))))) h
        simp only [D.vcomp_assoc] at hA
        rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv u) (D.id₂ s)), D.interchange, D.id_vcomp,
            D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
            ← D.vcomp_assoc (D.assocHom _ _ _), D.assoc_hom_inv, D.id_vcomp,
            D.leftUnitor_hom_inv, D.vcomp_id] at hA
        exact hA.symm
      simp only [(T.hom z' b).vcomp_assoc]
      exact congrArg (D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ f₂ (T.comp₁ x k))))
        (D.vcomp (D.hcomp mIdInv_a (D.id₂ t)) nat_a))) hTail
  rw [hLHS, hRHS]

/-- Generic right-whiskering lift for a 3-step bicategory square (used for both `sqA` and `sqB`). -/
private theorem bicat_lift_sq_whiskerR (B : Bicategory)
    {w0 w1 w4 w5 w6 w7 w8 : B.Obj}
    {p1 : B.Hom w7 w8} {p2 : B.Hom w6 w7} {p3 : B.Hom w1 w6}
    {q2 : B.Hom w5 w7} {q3 : B.Hom w1 w5}
    {r1 : B.Hom w4 w8} {r2 : B.Hom w5 w4}
    {r0 : B.Hom w1 w4} {u : B.Hom w6 w8}
    (z : B.Hom w0 w1)
    (k1 : B.Hom2 r0 (B.comp₁ r2 q3))
    (k2 : B.Hom2 (B.comp₁ r1 r2) (B.comp₁ p1 q2))
    (k3 : B.Hom2 (B.comp₁ q2 q3) (B.comp₁ p2 p3))
    (s : B.Hom2 u (B.comp₁ p1 p2))
    (t : B.Hom2 (B.comp₁ r1 r0) (B.comp₁ u p3))
    (hSq :
      B.vcomp (B.assocHom p1 p2 p3) (B.vcomp (B.hcomp s (B.id₂ p3)) t) =
      B.vcomp (B.hcomp (B.id₂ p1) k3)
        (B.vcomp (B.assocHom p1 q2 q3)
          (B.vcomp (B.hcomp k2 (B.id₂ q3))
            (B.vcomp (B.assocInv r1 r2 q3)
              (B.hcomp (B.id₂ r1) k1))))) :
    B.vcomp
      (B.hcomp (B.id₂ p1)
        (B.vcomp (B.assocHom p2 p3 z)
          (B.vcomp (B.hcomp k3 (B.id₂ z)) (B.assocInv q2 q3 z))))
      (B.vcomp
        (B.vcomp (B.assocHom p1 q2 (B.comp₁ q3 z))
          (B.vcomp (B.hcomp k2 (B.id₂ (B.comp₁ q3 z)))
            (B.assocInv r1 r2 (B.comp₁ q3 z))))
        (B.hcomp (B.id₂ r1)
          (B.vcomp (B.assocHom r2 q3 z) (B.hcomp k1 (B.id₂ z))))) =
    B.vcomp (B.assocHom p1 p2 (B.comp₁ p3 z))
      (B.vcomp (B.hcomp s (B.id₂ (B.comp₁ p3 z)))
        (B.vcomp (B.assocHom u p3 z)
          (B.vcomp (B.hcomp t (B.id₂ z))
            (B.assocInv r1 r0 z)))) := by
  have hW := congrArg (fun m => B.vcomp (B.hcomp (B.id₂ p1) (B.assocHom p2 p3 z))
    (B.vcomp (B.assocHom p1 (B.comp₁ p2 p3) z)
      (B.vcomp (B.hcomp m (B.id₂ z)) (B.assocInv r1 r0 z)))) hSq
  have hLHS :
      B.vcomp (B.hcomp (B.id₂ p1) (B.assocHom p2 p3 z))
        (B.vcomp (B.assocHom p1 (B.comp₁ p2 p3) z)
          (B.vcomp (B.hcomp (B.vcomp (B.assocHom p1 p2 p3) (B.vcomp (B.hcomp s (B.id₂ p3)) t)) (B.id₂ z))
            (B.assocInv r1 r0 z))) =
      B.vcomp (B.assocHom p1 p2 (B.comp₁ p3 z))
        (B.vcomp (B.hcomp s (B.id₂ (B.comp₁ p3 z)))
          (B.vcomp (B.assocHom u p3 z)
            (B.vcomp (B.hcomp t (B.id₂ z))
              (B.assocInv r1 r0 z)))) := by
    have hSp : B.hcomp (B.vcomp (B.assocHom p1 p2 p3) (B.vcomp (B.hcomp s (B.id₂ p3)) t)) (B.id₂ z) =
        B.vcomp (B.hcomp (B.assocHom p1 p2 p3) (B.id₂ z))
          (B.vcomp (B.hcomp (B.hcomp s (B.id₂ p3)) (B.id₂ z)) (B.hcomp t (B.id₂ z))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hSp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom p1 (B.comp₁ p2 p3) z),
        ← B.vcomp_assoc (B.hcomp (B.id₂ p1) (B.assocHom p2 p3 z)),
        B.pentagon p1 p2 p3 z, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocHom p1 p2 (B.comp₁ p3 z)))
    have hNat := B.assoc_natural s (B.id₂ p3) (B.id₂ z)
    rw [B.hcomp_id] at hNat
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ p1 p2) p3 z), ← hNat, B.vcomp_assoc]
  have hRHS :
      B.vcomp (B.hcomp (B.id₂ p1) (B.assocHom p2 p3 z))
        (B.vcomp (B.assocHom p1 (B.comp₁ p2 p3) z)
          (B.vcomp
            (B.hcomp
              (B.vcomp (B.hcomp (B.id₂ p1) k3)
                (B.vcomp (B.assocHom p1 q2 q3)
                  (B.vcomp (B.hcomp k2 (B.id₂ q3))
                    (B.vcomp (B.assocInv r1 r2 q3) (B.hcomp (B.id₂ r1) k1)))))
              (B.id₂ z))
            (B.assocInv r1 r0 z))) =
      B.vcomp
        (B.hcomp (B.id₂ p1)
          (B.vcomp (B.assocHom p2 p3 z)
            (B.vcomp (B.hcomp k3 (B.id₂ z)) (B.assocInv q2 q3 z))))
        (B.vcomp
          (B.vcomp (B.assocHom p1 q2 (B.comp₁ q3 z))
            (B.vcomp (B.hcomp k2 (B.id₂ (B.comp₁ q3 z)))
              (B.assocInv r1 r2 (B.comp₁ q3 z))))
          (B.hcomp (B.id₂ r1)
            (B.vcomp (B.assocHom r2 q3 z) (B.hcomp k1 (B.id₂ z))))) := by
    have hSp : B.hcomp
        (B.vcomp (B.hcomp (B.id₂ p1) k3)
          (B.vcomp (B.assocHom p1 q2 q3)
            (B.vcomp (B.hcomp k2 (B.id₂ q3))
              (B.vcomp (B.assocInv r1 r2 q3) (B.hcomp (B.id₂ r1) k1)))))
        (B.id₂ z) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ p1) k3) (B.id₂ z))
          (B.vcomp (B.hcomp (B.assocHom p1 q2 q3) (B.id₂ z))
            (B.vcomp (B.hcomp (B.hcomp k2 (B.id₂ q3)) (B.id₂ z))
              (B.vcomp (B.hcomp (B.assocInv r1 r2 q3) (B.id₂ z))
                (B.hcomp (B.hcomp (B.id₂ r1) k1) (B.id₂ z))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
          B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hSp]
    simp only [B.vcomp_assoc]
    have hNatK3 := (B.assoc_natural (B.id₂ p1) k3 (B.id₂ z)).symm
    rw [← B.vcomp_assoc (B.assocHom p1 (B.comp₁ p2 p3) z), hNatK3, B.vcomp_assoc]
    have hP1 :
        B.vcomp (B.assocHom p1 (B.comp₁ q2 q3) z) (B.hcomp (B.assocHom p1 q2 q3) (B.id₂ z)) =
        B.vcomp (B.hcomp (B.id₂ p1) (B.assocInv q2 q3 z))
          (B.vcomp (B.assocHom p1 q2 (B.comp₁ q3 z)) (B.assocHom (B.comp₁ p1 q2) q3 z)) := by
      have h := B.pentagon p1 q2 q3 z
      have h1 := congrArg (fun m => B.vcomp (B.hcomp (B.id₂ p1) (B.assocInv q2 q3 z)) m) h
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ p1) (B.assocInv q2 q3 z)) (B.hcomp (B.id₂ p1) (B.assocHom q2 q3 z)),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp] at h1
      exact h1
    rw [← B.vcomp_assoc (B.assocHom p1 (B.comp₁ q2 q3) z), hP1]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ p1) (B.hcomp k3 (B.id₂ z))), B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ p1) (B.assocHom p2 p3 z)), B.interchange, B.id_vcomp]
    apply congrArg (B.vcomp (B.hcomp (B.id₂ p1)
      (B.vcomp (B.assocHom p2 p3 z) (B.vcomp (B.hcomp k3 (B.id₂ z)) (B.assocInv q2 q3 z)))))
    apply congrArg (B.vcomp (B.assocHom p1 q2 (B.comp₁ q3 z)))
    have hNatK2 := (B.assoc_natural k2 (B.id₂ q3) (B.id₂ z)).symm
    rw [B.hcomp_id] at hNatK2
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ p1 q2) q3 z), hNatK2, B.vcomp_assoc]
    apply congrArg (B.vcomp (B.hcomp k2 (B.id₂ (B.comp₁ q3 z))))
    have hP2 :
        B.vcomp (B.assocHom (B.comp₁ r1 r2) q3 z) (B.hcomp (B.assocInv r1 r2 q3) (B.id₂ z)) =
        B.vcomp (B.assocInv r1 r2 (B.comp₁ q3 z))
          (B.vcomp (B.hcomp (B.id₂ r1) (B.assocHom r2 q3 z)) (B.assocHom r1 (B.comp₁ r2 q3) z)) := by
      have h := B.pentagon r1 r2 q3 z
      have h1 := congrArg (fun m => B.vcomp (B.assocInv r1 r2 (B.comp₁ q3 z))
        (B.vcomp m (B.hcomp (B.assocInv r1 r2 q3) (B.id₂ z)))) h
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.assocInv r1 r2 (B.comp₁ q3 z)) (B.assocHom r1 r2 (B.comp₁ q3 z)),
          B.assoc_inv_hom, B.id_vcomp, B.interchange, B.id_vcomp, B.assoc_hom_inv,
          B.hcomp_id, B.vcomp_id] at h1
      exact h1.symm
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ r1 r2) q3 z), hP2]
    simp only [B.vcomp_assoc]
    apply congrArg (B.vcomp (B.assocInv r1 r2 (B.comp₁ q3 z)))
    have hNatK1 := (B.assoc_natural (B.id₂ r1) k1 (B.id₂ z)).symm
    rw [← B.vcomp_assoc (B.assocHom r1 (B.comp₁ r2 q3) z), hNatK1, B.vcomp_assoc,
        B.assoc_hom_inv, B.vcomp_id, B.interchange, B.id_vcomp]
  exact hRHS.symm.trans (hW.symm.trans hLHS)

/-- RHS comparison for `yonedaCompNatRaw.pert`: combines Steps 1–6 via `sqA_lem` and `sqB_lem`
into `M_u3Inv`, `T.pentHom g₁ f₁ x k`, and `T.pentSrcNat β α (T.id₂ x) (T.id₂ k)`. -/
private theorem yonedaCompNat_pert_rhs_lem (T : GPSTricategory) {z' z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    let B := T.hom z' c
    let P := gpsCompR T z' z c k
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
    let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
    let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b3_z := T.assoc₂ g₁ f₁ x
    let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
    let b1_k := P.mapHom b1_z
    let b2_k := P.mapHom b2_z
    let b3_k := P.mapHom b3_z
    let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
    let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
    let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
    let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
    let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
    let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
    let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
    let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
    let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
    let u3 := T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
    let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)) (B.comp₁ b1_k b2_k) :=
      B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
    let M_u3Inv : B.Hom2 u3 (B.comp₁ b1 b2) :=
      B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
        (T.comp₃ ((T.hom b c).id₂ β)
          (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
    let c2R := T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
      (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
      ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
    let y2b := (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
    let q1_nat := (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
    let natInv_b := (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
    let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
      ((y2NatMod T z' z a b α k).app x)
    let st1 := B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ g_2)
      (B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R)))
    let st2 := B.hcomp (B.id₂ g_1)
      (B.vcomp (B.assocHom b1_fxk g_2' (B.comp₁ b2_k b3_k))
        (B.vcomp (B.hcomp y2b (B.id₂ (B.comp₁ b2_k b3_k))) (B.assocInv g_2 b1_k (B.comp₁ b2_k b3_k))))
    let st3' := B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ b1_fxk)
      (B.vcomp (B.assocHom b2_k' g_2'' b3_k) (B.vcomp (B.hcomp q1_nat (B.id₂ b3_k)) (B.assocInv g_2' b2_k b3_k))))
    let st4' := B.vcomp (B.assocHom b1 g_1' (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k)))
      (B.vcomp (B.hcomp natInv_b (B.id₂ (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k))))
        (B.assocInv g_1 b1_fxk (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k))))
    let st5 := B.hcomp (B.id₂ b1)
      (B.vcomp (B.assocHom b2 g_1'' (B.comp₁ g_2'' b3_k))
        (B.vcomp (B.hcomp ψ_y2a (B.id₂ (B.comp₁ g_2'' b3_k))) (B.assocInv g_1' b2_k' (B.comp₁ g_2'' b3_k))))
    let st6 := B.hcomp (B.id₂ b1) (B.hcomp (B.id₂ b2) (T.pentHom g₁ f₁ x k))
    B.vcomp st6 (B.vcomp st5 (B.vcomp st4' (B.vcomp st3' (B.vcomp st2 st1)))) =
    B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
      (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
        (B.vcomp (B.hcomp (B.id₂ u3) (T.pentHom g₁ f₁ x k))
          (B.vcomp (T.pentSrcNat β α (T.id₂ x) (T.id₂ k))
            (B.vcomp (B.assocInv g_1 (B.comp₁ g_2 a1_k) c4)
              (B.hcomp (B.id₂ g_1) (B.assocInv g_2 a1_k c4)))))) := by
  let B := T.hom z' c
  let P := gpsCompR T z' z c k
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3_z := T.assoc₂ g₁ f₁ x
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b1_k := P.mapHom b1_z
  let b2_k := P.mapHom b2_z
  let b3_k := P.mapHom b3_z
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
  let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
  let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
  let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
  let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
  let u1 := T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
  let u2 := T.comp₂ β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let u3 := T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
  let M_split_k : B.Hom2 u1 (B.comp₁ b1_k b2_k) :=
    B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
  let M_u3Inv : B.Hom2 u3 (B.comp₁ b1 b2) :=
    B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
      (T.comp₃ ((T.hom b c).id₂ β)
        (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
  let sp_k := gpsComp2Split T β (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let c2R := T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
    (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
    ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
  let y2b := (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
  let q1_nat := (T.assoc z' z b c).toFun.natHom
    (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
    ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let q_nat := (T.assoc z' z b c).toFun.natHom
    (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₂, T.comp₁ f₂ x), k))
    ((β, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let natInv_b := (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
  let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
    (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    ((y2NatMod T z' z a b α k).app x)
  let φ_B := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) β
    (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
    ((T.assoc z' z a b).toFun.natHom (a := ((f₁, x), k)) (b := ((f₂, x), k)) ((α, T.id₂ x), T.id₂ k))
  let hA := bicat_lift_sq_whiskerR B b3_k M_split_k y2b q1_nat sp_k q_nat
    (yonedaCompNat_pert_sqA_lem T β α x k)
  let hB := bicat_lift_sq_whiskerR B (B.comp₁ g_2'' b3_k) sp_k natInv_b ψ_y2a M_u3Inv φ_B
    (yonedaCompNat_pert_sqB_lem T β α x k)
  -- Split `st1` into its `M_split_k` prefix and `c2R` tail, then apply `hA` inside `B.hcomp (B.id₂ g_1)`
  have h123 :
      B.vcomp
        (B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ b1_fxk)
          (B.vcomp (B.assocHom b2_k' g_2'' b3_k) (B.vcomp (B.hcomp q1_nat (B.id₂ b3_k)) (B.assocInv g_2' b2_k b3_k)))))
        (B.vcomp
          (B.hcomp (B.id₂ g_1)
            (B.vcomp (B.assocHom b1_fxk g_2' (B.comp₁ b2_k b3_k))
              (B.vcomp (B.hcomp y2b (B.id₂ (B.comp₁ b2_k b3_k))) (B.assocInv g_2 b1_k (B.comp₁ b2_k b3_k)))))
          (B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ g_2)
            (B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R))))) =
      B.vcomp
        (B.hcomp (B.id₂ g_1) (B.vcomp (B.assocHom b1_fxk b2_k' (B.comp₁ g_2'' b3_k)) (B.hcomp sp_k (B.id₂ (B.comp₁ g_2'' b3_k)))))
        (B.hcomp (B.id₂ g_1)
          (B.vcomp (B.assocHom u2 g_2'' b3_k)
            (B.vcomp (B.hcomp q_nat (B.id₂ b3_k))
              (B.vcomp (B.assocInv g_2 u1 b3_k) (B.hcomp (B.id₂ g_2) c2R))))) := by
    have hSp1 :
        B.hcomp (B.id₂ g_2) (B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R)) =
        B.vcomp (B.hcomp (B.id₂ g_2) (B.vcomp (B.assocHom b1_k b2_k b3_k) (B.hcomp M_split_k (B.id₂ b3_k))))
          (B.hcomp (B.id₂ g_2) c2R) := by
      erw [B.interchange, B.id_vcomp, B.vcomp_assoc]
    erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    apply congrArg (B.hcomp (B.id₂ g_1))
    erw [hSp1, ← B.vcomp_assoc _ _ (B.hcomp (B.id₂ g_2) c2R),
        ← B.vcomp_assoc _ _ (B.hcomp (B.id₂ g_2) c2R), hA]
    dsimp only [B]
    repeat erw [(T.hom z' c).vcomp_assoc]
    rfl
  -- Apply `hB` to `st5 ∘ st4' ∘ (prefix of h123)`
  have h12345 :
      B.vcomp
        (B.hcomp (B.id₂ b1)
          (B.vcomp (B.assocHom b2 g_1'' (B.comp₁ g_2'' b3_k))
            (B.vcomp (B.hcomp ψ_y2a (B.id₂ (B.comp₁ g_2'' b3_k))) (B.assocInv g_1' b2_k' (B.comp₁ g_2'' b3_k)))))
        (B.vcomp
          (B.vcomp (B.assocHom b1 g_1' (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k)))
            (B.vcomp (B.hcomp natInv_b (B.id₂ (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k))))
              (B.assocInv g_1 b1_fxk (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k)))))
          (B.vcomp
            (B.hcomp (B.id₂ g_1) (B.vcomp (B.assocHom b1_fxk b2_k' (B.comp₁ g_2'' b3_k)) (B.hcomp sp_k (B.id₂ (B.comp₁ g_2'' b3_k)))))
            (B.hcomp (B.id₂ g_1)
              (B.vcomp (B.assocHom u2 g_2'' b3_k)
                (B.vcomp (B.hcomp q_nat (B.id₂ b3_k))
                  (B.vcomp (B.assocInv g_2 u1 b3_k) (B.hcomp (B.id₂ g_2) c2R))))))) =
      B.vcomp (B.assocHom b1 b2 (B.comp₁ g_1'' (B.comp₁ g_2'' b3_k)))
        (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ g_1'' (B.comp₁ g_2'' b3_k))))
          (B.vcomp (T.pentSrcNat β α (T.id₂ x) (T.id₂ k))
            (B.vcomp (B.assocInv g_1 (B.comp₁ g_2 a1_k) c4)
              (B.hcomp (B.id₂ g_1) (B.assocInv g_2 a1_k c4))))) := by
    erw [← B.vcomp_assoc _ (B.hcomp (B.id₂ g_1) (B.vcomp (B.assocHom b1_fxk _ _) _)),
        ← B.vcomp_assoc _ _ (B.hcomp (B.id₂ g_1) (B.vcomp (B.assocHom u2 _ _) _)), hB]
    dsimp only [B]
    repeat erw [(T.hom z' c).vcomp_assoc]
    apply congrArg ((T.hom z' c).vcomp ((T.hom z' c).assocHom b1 b2 ((T.hom z' c).comp₁ g_1'' ((T.hom z' c).comp₁ g_2'' b3_k))))
    apply congrArg ((T.hom z' c).vcomp ((T.hom z' c).hcomp M_u3Inv ((T.hom z' c).id₂ ((T.hom z' c).comp₁ g_1'' ((T.hom z' c).comp₁ g_2'' b3_k)))))
    -- Unfold `T.pentSrcNat` and cancel `assocHom`/`assocInv` on the right!
    dsimp only [GPSTricategoryData.pentSrcNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
      GPSTricategoryData.id₃]
    repeat erw [(T.hom z' c).vcomp_assoc]
    erw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).assocHom g_1 ((T.hom z' c).comp₁ g_2 a1_k) c4),
        (T.hom z' c).assoc_hom_inv, (T.hom z' c).id_vcomp]
    apply congrArg ((T.hom z' c).vcomp _)
    apply congrArg ((T.hom z' c).vcomp _)
    apply congrArg ((T.hom z' c).vcomp _)
    erw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1) _),
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp,
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp]
    apply congrArg ((T.hom z' c).hcomp ((T.hom z' c).id₂ g_1))
    repeat erw [(T.hom z' c).vcomp_assoc]
    erw [(T.hom z' c).assoc_hom_inv, (T.hom z' c).vcomp_id]
    rfl
  -- Finally push `st6 = B.hcomp (B.id₂ b1) (B.hcomp (B.id₂ b2) (T.pentHom g₁ f₁ x k))` past `assocHom` & `M_u3Inv`
  show B.vcomp (B.hcomp (B.id₂ b1) (B.hcomp (B.id₂ b2) (T.pentHom g₁ f₁ x k))) _ = _
  erw [h123, h12345]
  have hNatP := (B.assoc_natural (B.id₂ b1) (B.id₂ b2) (T.pentHom g₁ f₁ x k)).symm
  rw [B.hcomp_id] at hNatP
  have hSwP :
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ b1 b2)) (T.pentHom g₁ f₁ x k))
        (B.hcomp M_u3Inv (B.id₂ (B.comp₁ g_1'' (B.comp₁ g_2'' b3_k)))) =
      B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
        (B.hcomp (B.id₂ u3) (T.pentHom g₁ f₁ x k)) := by
    erw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]; rfl
  dsimp only [B] at hNatP hSwP ⊢
  erw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ b1) _), ← hNatP,
       (T.hom z' c).vcomp_assoc,
       ← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ ((T.hom z' c).comp₁ b1 b2)) (T.pentHom g₁ f₁ x k)),
       hSwP, (T.hom z' c).vcomp_assoc]
  rfl

/-- Helper: evaluates `((θ.vcomp η).nat k).app x` for any `Diag2Cell.vcomp`. -/
private theorem diag2_vcomp_nat_app {Δ : DiagData} {a c : Δ.Obj}
    {F G H : Diag1Cell Δ a c} (θ : Diag2Cell G H) (η : Diag2Cell F G)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj)
    (h1 : (Δ.K c z').comp₁ ((H.nat k).app x) ((Δ.D c k).mapHom ((Δ.K c z).comp₁ ((θ.app z).app x) ((η.app z).app x))) =
          (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((H.nat k).app x) ((Δ.D c k).mapHom ((θ.app z).app x))) ((Δ.D c k).mapHom ((η.app z).app x)))
    (h2 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((G.nat k).app x)) ((Δ.D c k).mapHom ((η.app z).app x)) =
          (Δ.K c z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((Δ.K c z').comp₁ ((G.nat k).app x) ((Δ.D c k).mapHom ((η.app z).app x))))
    (h3 : (Δ.K c z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((Δ.K c z').comp₁ ((η.app z').app ((Δ.D a k).mapObj x)) ((F.nat k).app x)) =
          (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((η.app z').app ((Δ.D a k).mapObj x))) ((F.nat k).app x)) :
    ((θ.vcomp η).nat k).app x =
      (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ h3)
        ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((θ.app z').app ((Δ.D a k).mapObj x))) ((η.nat k).app x))
          ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ h2)
            ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((θ.nat k).app x) ((Δ.K c z').id₂ ((Δ.D c k).mapHom ((η.app z).app x))))
              ((Δ.K c z').eqToHom₂ h1)))) := by
  have hEqApp : ∀ {D₁ D₂ : Strict2Cat} {P Q : Strict2Functor D₁ D₂}
      {ξ₁ ξ₂ : Strict2PsNat P Q} (h : ξ₁ = ξ₂) (u : D₁.Obj),
      ((PsNat2Cat D₁ D₂).eqToHom₂ h).app u = D₂.eqToHom₂ (congrArg (fun ξ => ξ.app u) h) :=
    fun h _ => by cases h; rfl
  dsimp only [Diag2Cell.vcomp, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  erw [hEqApp, hEqApp, hEqApp]
  rfl

/-- Helper: evaluates `((Diag2Cell.whiskerL G θ).nat k).app x`. -/
private theorem diag2_whiskerL_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj)
    (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x)) ((G.nat k).app ((F₂.app z).mapObj x)))
            ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x))) =
          (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
            ((Δ.K c z').comp₁ ((G.nat k).app ((F₂.app z).mapObj x)) ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x)))))
    (p2 : (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
            ((Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.D b k).mapHom ((θ.app z).app x))) ((G.nat k).app ((F₁.app z).mapObj x))) =
          (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((θ.app z).app x))))
            ((G.nat k).app ((F₁.app z).mapObj x)))
    (p3 : (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x)))
            ((G.nat k).app ((F₁.app z).mapObj x)) =
          (Δ.K c z').comp₁ ((G.app z').mapHom ((θ.app z').app ((Δ.D a k).mapObj x)))
            ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₁.nat k).app x)) ((G.nat k).app ((F₁.app z).mapObj x)))) :
    ((Diag2Cell.whiskerL G θ).nat k).app x =
      (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
        ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((G.app z').mapHom2 ((θ.nat k).app x)) ((Δ.K c z').id₂ ((G.nat k).app ((F₁.app z).mapObj x))))
          ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
            ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G.app z').mapHom ((F₂.nat k).app x))) ((G.nat k).natHom ((θ.app z).app x)))
              ((Δ.K c z').eqToHom₂ p1)))) := by
  have hEqApp : ∀ {D₁ D₂ : Strict2Cat} {P Q : Strict2Functor D₁ D₂}
      {ξ₁ ξ₂ : Strict2PsNat P Q} (h : ξ₁ = ξ₂) (u : D₁.Obj),
      ((PsNat2Cat D₁ D₂).eqToHom₂ h).app u = D₂.eqToHom₂ (congrArg (fun ξ => ξ.app u) h) :=
    fun h _ => by cases h; rfl
  dsimp only [Diag2Cell.whiskerL, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  erw [hEqApp, hEqApp, hEqApp]
  rfl

/-- Helper: evaluates `((Diag2Cell.whiskerR η F).nat k).app x`. -/
private theorem diag2_whiskerR_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj)
    (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((G₂.nat k).app ((F.app z).mapObj x)))
            ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x))) =
          (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
            ((Δ.K c z').comp₁ ((G₂.nat k).app ((F.app z).mapObj x)) ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x)))))
    (p2 : (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
            ((Δ.K c z').comp₁ ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))) ((G₁.nat k).app ((F.app z).mapObj x))) =
          (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))))
            ((G₁.nat k).app ((F.app z).mapObj x)))
    (p3 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x))) ((G₁.app z').mapHom ((F.nat k).app x)))
            ((G₁.nat k).app ((F.app z).mapObj x)) =
          (Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x)))
            ((Δ.K c z').comp₁ ((G₁.app z').mapHom ((F.nat k).app x)) ((G₁.nat k).app ((F.app z).mapObj x)))) :
    ((Diag2Cell.whiskerR η F).nat k).app x =
      (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
        ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((η.app z').natInv ((F.nat k).app x)) ((Δ.K c z').id₂ ((G₁.nat k).app ((F.app z).mapObj x))))
          ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
            ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G₂.app z').mapHom ((F.nat k).app x))) ((η.nat k).app ((F.app z).mapObj x)))
              ((Δ.K c z').eqToHom₂ p1)))) := by
  have hEqApp : ∀ {D₁ D₂ : Strict2Cat} {P Q : Strict2Functor D₁ D₂}
      {ξ₁ ξ₂ : Strict2PsNat P Q} (h : ξ₁ = ξ₂) (u : D₁.Obj),
      ((PsNat2Cat D₁ D₂).eqToHom₂ h).app u = D₂.eqToHom₂ (congrArg (fun ξ => ξ.app u) h) :=
    fun h _ => by cases h; rfl
  dsimp only [Diag2Cell.whiskerR, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  erw [hEqApp, hEqApp, hEqApp]
  rfl

private theorem strictifyPsNat_natInv_single {B C : Bicategory} {G₁ G₂ : Pseudofunctor B C}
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
  rw [← h0]; erw [← S.vcomp_assoc, (strictifyPsNat η).nat_inv_hom (.cons α .nil), S.id_vcomp]; rfl

private theorem s2_mid_swap_4 (B : Bicategory)
    {w0 w1 w2 w3 w4 w2' w3' w2'' : B.Obj}
    (b1 : B.Hom w3' w4) (g_1 : B.Hom w3 w4) (g_1' : B.Hom w2' w3')
    (b1_fxk : B.Hom w2' w3) (g_2 : B.Hom w2 w3) (g_2' : B.Hom w1 w2')
    (b1_k : B.Hom w1 w2) (b2_k : B.Hom w0 w1) (b2_k' : B.Hom w2'' w2') (g_2'' : B.Hom w0 w2'')
    (y2b : B.Hom2 (B.comp₁ g_2 b1_k) (B.comp₁ b1_fxk g_2'))
    (q1_nat : B.Hom2 (B.comp₁ g_2' b2_k) (B.comp₁ b2_k' g_2''))
    (natInv_b : B.Hom2 (B.comp₁ g_1 b1_fxk) (B.comp₁ b1 g_1')) :
    let S := strictifyBicat B
    (S.vcomp
      (S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (S.id₂ (.cons g_1' .nil)) (lift2 B q1_nat)) :
        S.Hom2 (.cons b1 (.cons g_1' (.cons g_2' (.cons b2_k .nil))))
               (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' .nil)))))
      (S.vcomp
        (S.hcomp (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons g_2' .nil))) (S.id₂ (.cons b2_k .nil)) :
          S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil))))
                 (.cons b1 (.cons g_1' (.cons g_2' (.cons b2_k .nil)))))
        (S.hcomp (S.hcomp (S.id₂ (.cons g_1 .nil)) (lift2 B y2b)) (S.id₂ (.cons b2_k .nil)) :
          S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k .nil))))
                 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil)))))) :
      S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k .nil))))
             (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' .nil))))) =
    S.vcomp
      (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' .nil))) :
        S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' .nil))))
               (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' .nil)))))
      (S.vcomp
        (S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (lift2 B q1_nat) :
          S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil))))
                 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' .nil)))))
        (S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k .nil))) :
          S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k .nil))))
                 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil)))))) := by
  intro S
  have hA1 : S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (S.id₂ (.cons g_1' .nil)) (lift2 B q1_nat)) =
      (S.hcomp (S.id₂ (.cons b1 (.cons g_1' .nil))) (lift2 B q1_nat) : S.Hom2 _ _) := by
    have h := S.hcomp_assoc (S.id₂ (.cons b1 .nil)) (S.id₂ (.cons g_1' .nil)) (lift2 B q1_nat)
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h; erw [S.hcomp_id] at h; exact h.symm
  have hA2 : S.hcomp (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons g_2' .nil))) (S.id₂ (.cons b2_k .nil)) =
      (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons g_2' (.cons b2_k .nil))) : S.Hom2 _ _) := by
    have h := S.hcomp_assoc (lift2 B natInv_b) (S.id₂ (.cons g_2' .nil)) (S.id₂ (.cons b2_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h; erw [S.hcomp_id] at h; exact h
  have hA3 : S.hcomp (S.hcomp (S.id₂ (.cons g_1 .nil)) (lift2 B y2b)) (S.id₂ (.cons b2_k .nil)) =
      (S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k .nil))) : S.Hom2 _ _) := by
    have h := S.hcomp_assoc (S.id₂ (.cons g_1 .nil)) (lift2 B y2b) (S.id₂ (.cons b2_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h; exact h
  rw [hA1, hA2, hA3, ← S.vcomp_assoc, ← S.vcomp_assoc]
  apply congrArg (fun m => S.vcomp m _)
  rw [S.interchange, S.interchange, S.id_vcomp, S.vcomp_id, S.vcomp_id, S.id_vcomp]

set_option maxHeartbeats 800000 in
/-- Helper: unpacks `((whiskerR (y₂ β) (y₁ f₂) • whiskerL (y₁ g₁) (y₂ α)) • binCompRaw g₁ f₁).nat k`
at `x` into a 5-step composite `R6 ∘ R5 ∘ R4' ∘ R3' ∘ R2` in `strictifyBicat (T.hom z' c)`. -/
private theorem yonedaCompNatRaw_pert_eta (T : GPSTricategory) {a b c z' z : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' c
    let S := strictifyBicat B
    let P := gpsCompR T z' z c k
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
    let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
    let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b3_z := T.assoc₂ g₁ f₁ x
    let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
    let b1_k := P.mapHom b1_z
    let b2_k := P.mapHom b2_z
    let b3_k := P.mapHom b3_z
    let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
    let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
    let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
    let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
    let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
    let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
    let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
    let y2b := (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
    let q1_nat := (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
    let natInv_b := (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
    let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
      ((y2NatMod T z' z a b α k).app x)
    let R2 : S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil)))))
                    (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k (.cons b3_k .nil))))
    let R3' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil)))))
                     (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil)))
    let R4' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                     (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
    let R5 : S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                    (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' (.cons b3_k .nil))))
    let R6 : S.Hom2 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil)))))
                    (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 (.cons b2 .nil))) (lift32 B (T.pentHom g₁ f₁ x k))
    ((((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
        (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).nat k).app x) =
    S.vcomp R6 (S.vcomp R5 (S.vcomp R4' (S.vcomp R3' R2))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  let P := gpsCompR T z' z c k
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3_z := T.assoc₂ g₁ f₁ x
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b1_k := P.mapHom b1_z
  let b2_k := P.mapHom b2_z
  let b3_k := P.mapHom b3_z
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
  let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
  let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
  let y2b : B.Hom2 (B.comp₁ g_2 b1_k) (B.comp₁ b1_fxk g_2') :=
    (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
  let q1_nat : B.Hom2 (B.comp₁ g_2' b2_k) (B.comp₁ b2_k' g_2'') :=
    (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let natInv_b : B.Hom2 (B.comp₁ g_1 b1_fxk) (B.comp₁ b1 g_1') :=
    (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
  let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
    (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    ((y2NatMod T z' z a b α k).app x)
  let R2 : S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil)))))
                  (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k (.cons b3_k .nil))))
  let R3' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil)))))
                   (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil)))
  let R4' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                   (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
  let R5 : S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' (.cons b3_k .nil))))
  let R6 : S.Hom2 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 (.cons b2 .nil))) (lift32 B (T.pentHom g₁ f₁ x k))
  have hId2Split : ∀ {w0 w1 w2 w3 : B.Obj} (p : B.Hom w2 w3) (q : B.Hom w1 w2)
      {r1 r2 : BicatPath1 B w0 w1} (X : S.Hom2 r1 r2),
      S.hcomp (S.id₂ (.cons p (.cons q .nil))) X =
      S.hcomp (S.id₂ (.cons p .nil)) (S.hcomp (S.id₂ (.cons q .nil)) X) := fun {_ _ _ _} p q {_ _} X => by
    have h := S.hcomp_assoc (S.id₂ (.cons p .nil)) (S.id₂ (.cons q .nil)) X
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h
    erw [S.hcomp_id] at h
    exact h
  have hWR :
      (((Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)).nat k).app x) =
      (S.vcomp
        (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons g_2' .nil)))
        (S.hcomp (S.id₂ (.cons g_1 .nil)) (lift2 B y2b)) :
        S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k .nil))) (.cons b1 (.cons g_1' (.cons g_2' .nil)))) := by
    refine (diag2_whiskerR_nat_app (Δ := gpsDiagData T) (y₂ T β) (y₁ T f₂) k x rfl rfl rfl).trans
      ((s2_vcomp_eqToHom₂_3' ((gpsDiagData T).K c z') rfl rfl rfl _ _).trans ?_)
    exact congr (congrArg S.vcomp
        (congrArg (fun m => S.hcomp m (S.id₂ (.cons g_2' .nil)))
          (strictifyPsNat_natInv_single (gpsCompL₂ T z' b c β) (T.assoc₂ f₂ x k))))
      (congrArg (S.hcomp (S.id₂ (.cons g_1 .nil))) (y2_nat_app T z' z b c β k (T.comp₁ f₂ x)))
  have hWL :
      (((Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)).nat k).app x) =
      (S.vcomp
        (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil)))
        (S.hcomp (S.id₂ (.cons g_1' .nil)) (lift2 B q1_nat)) :
        S.Hom2 (.cons g_1' (.cons g_2' (.cons b2_k .nil))) (.cons b2 (.cons g_1'' (.cons g_2'' .nil)))) := by
    refine (diag2_whiskerL_nat_app (Δ := gpsDiagData T) (y₁ T g₁) (y₂ T α) k x rfl rfl rfl).trans
      ((s2_vcomp_eqToHom₂_3' ((gpsDiagData T).K c z') rfl rfl rfl _ _).trans ?_)
    refine congr (congrArg S.vcomp ?_) ?_
    · exact congrArg (fun m => S.hcomp m (S.id₂ (.cons g_2'' .nil)))
        ((congrArg (strictifyMap (gpsCompL T z' b c g₁)).mapHom2 (y2_nat_app T z' z a b α k x)).trans
          (strictifyMap_gpsCompL_lift2 T g₁ _ _ _ _ ((y2NatMod T z' z a b α k).app x)))
    · exact congrArg (S.hcomp (S.id₂ (.cons g_1' .nil)))
        (y1_nat_natHom_single T g₁ k (T.comp₂ α (T.id₂ x)))
  have hMid :
      ((((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).nat k).app x)) =
      S.vcomp
        (S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil))) :
          S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' .nil))))
                 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' .nil)))))
        (S.vcomp
          (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' .nil))) :
            S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' .nil))))
                   (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' .nil)))))
          (S.vcomp
            (S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (lift2 B q1_nat) :
              S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil))))
                     (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' .nil)))))
            (S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k .nil))) :
              S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k .nil))))
                     (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k .nil))))))) := by
    refine (diag2_vcomp_nat_app (Δ := gpsDiagData T) (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)) k x rfl rfl rfl).trans
      ((s2_vcomp_eqToHom₂_3' ((gpsDiagData T).K c z') rfl rfl rfl _ _).trans ?_)
    refine (congr (congrArg S.vcomp (congrArg (S.hcomp (S.id₂ (.cons b1 .nil))) hWL))
      (congrArg (fun m => S.hcomp m (S.id₂ (.cons b2_k .nil))) hWR)).trans ?_
    refine (congr (congrArg S.vcomp (Strict2Cat.hL_vcomp S (.cons b1 .nil) _ _))
      (Strict2Cat.hR_vcomp S (.cons b2_k .nil) _ _)).trans ((S.vcomp_assoc _ _ _).trans ?_)
    apply congrArg (S.vcomp (S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil)))))
    exact s2_mid_swap_4 B b1 g_1 g_1' b1_fxk g_2 g_2' b1_k b2_k b2_k' g_2'' y2b q1_nat natInv_b
  refine (diag2_vcomp_nat_app (Δ := gpsDiagData T)
        (Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)) (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)))
        (binCompRaw T g₁ f₁) k x rfl rfl rfl).trans
    ((s2_vcomp_eqToHom₂_3' ((gpsDiagData T).K c z') rfl rfl rfl _ _).trans ?_)
  refine (congrArg (S.vcomp R6) (congrArg (fun m => S.hcomp m (S.id₂ (.cons b3_k .nil))) hMid)).trans ?_
  apply congrArg (S.vcomp R6)
  have hR5 : S.hcomp (S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil)))) (S.id₂ (.cons b3_k .nil)) = R5 := by
    have h1 := S.hcomp_assoc (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil))) (S.id₂ (.cons b3_k .nil))
    have h2 := S.hcomp_assoc (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' .nil)) (S.id₂ (.cons b3_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h1 h2
    rw [S.id_vcomp, S.vcomp_id] at h1 h2
    erw [S.hcomp_id] at h2
    rw [h1, h2]; rfl
  have hR4' : S.hcomp (S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' .nil)))) (S.id₂ (.cons b3_k .nil)) = R4' := by
    have h := S.hcomp_assoc (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' .nil))) (S.id₂ (.cons b3_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h
    erw [S.hcomp_id] at h
    exact h
  have hR3' : S.hcomp (S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (lift2 B q1_nat)) (S.id₂ (.cons b3_k .nil)) = R3' := by
    have h := S.hcomp_assoc (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
    rw [S.id_vcomp, S.vcomp_id] at h
    exact h
  have hR2 : S.hcomp (S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k .nil)))) (S.id₂ (.cons b3_k .nil)) = R2 := by
    have h1 := S.hcomp_assoc (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k .nil))) (S.id₂ (.cons b3_k .nil))
    have h2 := S.hcomp_assoc (lift2 B y2b) (S.id₂ (.cons b2_k .nil)) (S.id₂ (.cons b3_k .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h1 h2
    rw [S.id_vcomp, S.vcomp_id] at h1 h2
    erw [S.hcomp_id] at h2
    rw [h1, h2]; rfl
  exact (Strict2Cat.hR_vcomp S (.cons b3_k .nil) _ _).trans
    (congr (congrArg S.vcomp hR5)
      ((Strict2Cat.hR_vcomp S (.cons b3_k .nil) _ _).trans
        (congr (congrArg S.vcomp hR4')
          ((Strict2Cat.hR_vcomp S (.cons b3_k .nil) _ _).trans
            (congr (congrArg S.vcomp hR3') hR2)))))

/-- Helper: splits `S.hcomp (S.id₂ (.cons p (.cons q .nil))) X` into two left-whiskerings. -/
private theorem s2_hcomp_id2_split (B : Bicategory) {w0 w1 w2 w3 : B.Obj}
    (p : B.Hom w2 w3) (q : B.Hom w1 w2) {r1 r2 : BicatPath1 B w0 w1}
    (X : (strictifyBicat B).Hom2 r1 r2) :
    (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons p (.cons q .nil))) X =
      (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons p .nil))
        ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons q .nil)) X) := by
  let S := strictifyBicat B
  have h := S.hcomp_assoc (S.id₂ (.cons p .nil)) (S.id₂ (.cons q .nil)) X
  change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h
  rw [S.id_vcomp, S.vcomp_id] at h
  erw [S.hcomp_id] at h
  exact h

/-- Conjugated LHS of `yonedaCompNatRaw_pert` (purely in `strictifyBicat (T.hom z' c)`,
zero `Diag2Cell` unfolding). -/
private theorem yonedaCompNatRaw_pert_lhs_conj (T : GPSTricategory) {a b c z' z : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' c
    let S := strictifyBicat B
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
    let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
    let a1 := T.assoc₂ g₂ f₂ (T.comp₁ x k)
    let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ (T.comp₁ x k))
    let u := T.assoc₂ (T.comp₁ g₂ f₂) x k
    let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
    let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
    let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
    let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
    let u3 := T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
    let M_u3Inv : B.Hom2 u3 (B.comp₁ b1 b2) :=
      B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
        (T.comp₃ ((T.hom b c).id₂ β)
          (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
    let L3 : S.Hom2 (.cons a1 (.cons a2 (.cons a3 .nil))) (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
      S.hcomp (lift23 B (yonedaCompNatBicat T z' β α (T.comp₁ x k))) (S.id₂ (.cons a3 .nil))
    let L2 : S.Hom2 (.cons a1 (.cons u (.cons c4 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
      S.hcomp (S.id₂ (.cons a1 .nil)) (lift2 B ((y2NatMod T z' z a c (T.comp₂ β α) k).app x))
    let L1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil)))) (.cons a1 (.cons u (.cons c4 .nil))) :=
      S.hcomp (lift32 B (T.pentHom g₂ f₂ x k)) (S.id₂ (.cons c4 .nil))
    B.vcomp (r4Hom B b1 b2 b3 a3)
      (B.vcomp (S.vcomp L3 (S.vcomp L2 L1)) (r4Inv B g_1 g_2 a1_k c4)) =
    B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
      (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
        (B.vcomp (T.pentTgtNat β α (T.id₂ x) (T.id₂ k))
          (B.vcomp (B.hcomp (T.pentHom g₂ f₂ x k) (B.id₂ c4))
            (B.vcomp (B.assocInv g_1 (B.comp₁ g_2 a1_k) c4)
              (B.hcomp (B.id₂ g_1) (B.assocInv g_2 a1_k c4)))))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let a1 := T.assoc₂ g₂ f₂ (T.comp₁ x k)
  let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ (T.comp₁ x k))
  let u := T.assoc₂ (T.comp₁ g₂ f₂) x k
  let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
  let L3 : S.Hom2 (.cons a1 (.cons a2 (.cons a3 .nil))) (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
    S.hcomp (lift23 B (yonedaCompNatBicat T z' β α (T.comp₁ x k))) (S.id₂ (.cons a3 .nil))
  let y2ba : B.Hom2 (B.comp₁ u c4) (B.comp₁ a2 a3) :=
    (y2NatMod T z' z a c (T.comp₂ β α) k).app x
  let L2 : S.Hom2 (.cons a1 (.cons u (.cons c4 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (lift2 B y2ba)
  let L1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil)))) (.cons a1 (.cons u (.cons c4 .nil))) :=
    S.hcomp (lift32 B (T.pentHom g₂ f₂ x k)) (S.id₂ (.cons c4 .nil))
  have hSplit :
      B.vcomp (r4Hom B b1 b2 b3 a3)
        (B.vcomp (B.vcomp L3 (B.vcomp L2 L1)) (r4Inv B g_1 g_2 a1_k c4)) =
      B.vcomp (B.vcomp (r4Hom B b1 b2 b3 a3) (B.vcomp L3 (r3Inv B a1 a2 a3)))
        (B.vcomp (B.vcomp (r3Hom B a1 a2 a3) (B.vcomp L2 (r3Inv B a1 u c4)))
          (B.vcomp (r3Hom B a1 u c4) (B.vcomp L1 (r4Inv B g_1 g_2 a1_k c4)))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r3Inv B a1 a2 a3) (r3Hom B a1 a2 a3), r3_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r3Inv B a1 u c4) (r3Hom B a1 u c4), r3_inv_hom, B.id_vcomp]
  have hL3 : B.vcomp (r4Hom B b1 b2 b3 a3) (B.vcomp L3 (r3Inv B a1 a2 a3)) =
      B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3))
        (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3)
          (B.vcomp (B.hcomp (yonedaCompNatBicat T z' β α (T.comp₁ x k)) (B.id₂ a3))
            (B.assocInv a1 a2 a3))) :=
    r4_conj_hcomp_lift23_id B a3 (yonedaCompNatBicat T z' β α (T.comp₁ x k))
  have hL2 : B.vcomp (r3Hom B a1 a2 a3) (B.vcomp L2 (r3Inv B a1 u c4)) =
      B.hcomp (B.id₂ a1) y2ba :=
    r3_conj_hcomp_id_lift2 B a1 y2ba
  have hL1 : B.vcomp (r3Hom B a1 u c4) (B.vcomp L1 (r4Inv B g_1 g_2 a1_k c4)) =
      B.vcomp (B.assocHom a1 u c4)
        (B.vcomp (B.hcomp (T.pentHom g₂ f₂ x k) (B.id₂ c4))
          (B.vcomp (B.assocInv g_1 (B.comp₁ g_2 a1_k) c4)
            (B.hcomp (B.id₂ g_1) (B.assocInv g_2 a1_k c4)))) :=
    r3_conj_hcomp_lift32_id B c4 (T.pentHom g₂ f₂ x k)
  refine hSplit.trans ((congr (congrArg B.vcomp hL3) (congr (congrArg B.vcomp hL2) hL1)).trans ?_)
  simp only [B.vcomp_assoc]
  let M_u3Inv := B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
    (T.comp₃ ((T.hom b c).id₂ β) (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
  have hL :
      B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3))
        (B.vcomp (B.assocHom b1 (B.comp₁ b2 b3) a3)
          (B.vcomp (B.hcomp (yonedaCompNatBicat T z' β α (T.comp₁ x k)) (B.id₂ a3))
            (B.vcomp (B.assocInv a1 a2 a3) (B.hcomp (B.id₂ a1) y2ba)))) =
      B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
        (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
          (B.vcomp (T.pentTgtNat β α (T.id₂ x) (T.id₂ k)) (B.assocInv a1 u c4))) :=
    yonedaCompNat_pert_lhs_lem T β α x k
  rw [← B.vcomp_assoc (B.assocInv a1 a2 a3) (B.hcomp (B.id₂ a1) y2ba),
      ← B.vcomp_assoc (B.hcomp (yonedaCompNatBicat T z' β α (T.comp₁ x k)) (B.id₂ a3)),
      ← B.vcomp_assoc (B.assocHom b1 (B.comp₁ b2 b3) a3),
      ← B.vcomp_assoc (B.hcomp (B.id₂ b1) (B.assocHom b2 b3 a3)),
      hL]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv a1 u c4) (B.assocHom a1 u c4), B.assoc_inv_hom, B.id_vcomp]

/-- Conjugated RHS of `yonedaCompNatRaw_pert` (purely in `strictifyBicat (T.hom z' c)`,
zero `Diag2Cell` unfolding). -/
private theorem yonedaCompNatRaw_pert_rhs_conj (T : GPSTricategory) {a b c z' z : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' c
    let S := strictifyBicat B
    let P := gpsCompR T z' z c k
    let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
    let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
    let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
    let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
    let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let b3_z := T.assoc₂ g₁ f₁ x
    let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
    let b1_k := T.comp₂ b1_z (T.id₂ k)
    let b2_k := T.comp₂ b2_z (T.id₂ k)
    let b3_k := T.comp₂ b3_z (T.id₂ k)
    let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
    let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
    let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
    let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
    let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
    let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
    let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
    let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
    let u3 := T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
    let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)) (B.comp₁ b1_k b2_k) :=
      B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
    let M_u3Inv : B.Hom2 u3 (B.comp₁ b1 b2) :=
      B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
        (T.comp₃ ((T.hom b c).id₂ β)
          (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
    let c2R := T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
      (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
      ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
    let y2b := (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
    let q1_nat := (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
    let natInv_b := (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
    let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
      ((y2NatMod T z' z a b α k).app x)
    let m1 := B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R)
    let R1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil))))
                    (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons g_1 (.cons g_2 .nil))) (lift23 B m1)
    let R2 : S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil)))))
                    (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k (.cons b3_k .nil))))
    let R3' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil)))))
                     (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil)))
    let R4' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                     (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
    let R5 : S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                    (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))) :=
      S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' (.cons b3_k .nil))))
    let R6 : S.Hom2 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil)))))
                    (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 (.cons b2 .nil))) (lift32 B (T.pentHom g₁ f₁ x k))
    B.vcomp (r4Hom B b1 b2 b3 a3)
      (B.vcomp (S.vcomp (S.vcomp R6 (S.vcomp R5 (S.vcomp R4' (S.vcomp R3' R2)))) R1)
        (r4Inv B g_1 g_2 a1_k c4)) =
    B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3))
      (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3)))
        (B.vcomp (B.hcomp (B.id₂ u3) (T.pentHom g₁ f₁ x k))
          (B.vcomp (T.pentSrcNat β α (T.id₂ x) (T.id₂ k))
            (B.vcomp (B.assocInv g_1 (B.comp₁ g_2 a1_k) c4)
              (B.hcomp (B.id₂ g_1) (B.assocInv g_2 a1_k c4)))))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  let P := gpsCompR T z' z c k
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3_z := T.assoc₂ g₁ f₁ x
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b1_k := T.comp₂ b1_z (T.id₂ k)
  let b2_k := T.comp₂ b2_z (T.id₂ k)
  let b3_k := T.comp₂ b3_z (T.id₂ k)
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
  let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
  let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
  let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
  let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)) (B.comp₁ b1_k b2_k) :=
    B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
  let c2R := T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
    (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
    ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
  let y2b : B.Hom2 (B.comp₁ g_2 b1_k) (B.comp₁ b1_fxk g_2') :=
    (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
  let q1_nat : B.Hom2 (B.comp₁ g_2' b2_k) (B.comp₁ b2_k' g_2'') :=
    (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let natInv_b : B.Hom2 (B.comp₁ g_1 b1_fxk) (B.comp₁ b1 g_1') :=
    (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
  let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
    (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    ((y2NatMod T z' z a b α k).app x)
  let m1 := B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R)
  let R1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil))))
                  (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 (.cons g_2 .nil))) (lift23 B m1)
  let R2 : S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil)))))
                  (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k (.cons b3_k .nil))))
  let R3' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil)))))
                   (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil)))
  let R4' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                   (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
  let R5 : S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' (.cons b3_k .nil))))
  let R6 : S.Hom2 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 (.cons b2 .nil))) (lift32 B (T.pentHom g₁ f₁ x k))
  have hSplitR :
      B.vcomp (r4Hom B b1 b2 b3 a3)
        (B.vcomp (B.vcomp (B.vcomp R6 (B.vcomp R5 (B.vcomp R4' (B.vcomp R3' R2)))) R1) (r4Inv B g_1 g_2 a1_k c4)) =
      B.vcomp (B.vcomp (r4Hom B b1 b2 b3 a3) (B.vcomp R6 (r5Inv B b1 b2 g_1'' g_2'' b3_k)))
        (B.vcomp (B.vcomp (r5Hom B b1 b2 g_1'' g_2'' b3_k) (B.vcomp R5 (r5Inv B b1 g_1' b2_k' g_2'' b3_k)))
          (B.vcomp (B.vcomp (r5Hom B b1 g_1' b2_k' g_2'' b3_k) (B.vcomp R4' (r5Inv B g_1 b1_fxk b2_k' g_2'' b3_k)))
            (B.vcomp (B.vcomp (r5Hom B g_1 b1_fxk b2_k' g_2'' b3_k) (B.vcomp R3' (r5Inv B g_1 b1_fxk g_2' b2_k b3_k)))
              (B.vcomp (B.vcomp (r5Hom B g_1 b1_fxk g_2' b2_k b3_k) (B.vcomp R2 (r5Inv B g_1 g_2 b1_k b2_k b3_k)))
                (B.vcomp (r5Hom B g_1 g_2 b1_k b2_k b3_k) (B.vcomp R1 (r4Inv B g_1 g_2 a1_k c4))))))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r5Inv B b1 b2 g_1'' g_2'' b3_k) (r5Hom B b1 b2 g_1'' g_2'' b3_k), r5_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r5Inv B b1 g_1' b2_k' g_2'' b3_k) (r5Hom B b1 g_1' b2_k' g_2'' b3_k), r5_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r5Inv B g_1 b1_fxk b2_k' g_2'' b3_k) (r5Hom B g_1 b1_fxk b2_k' g_2'' b3_k), r5_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r5Inv B g_1 b1_fxk g_2' b2_k b3_k) (r5Hom B g_1 b1_fxk g_2' b2_k b3_k), r5_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r5Inv B g_1 g_2 b1_k b2_k b3_k) (r5Hom B g_1 g_2 b1_k b2_k b3_k), r5_inv_hom, B.id_vcomp]
  have hC1 : B.vcomp (r5Hom B g_1 g_2 b1_k b2_k b3_k) (B.vcomp R1 (r4Inv B g_1 g_2 a1_k c4)) =
      B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ g_2) m1) := by
    dsimp only [R1, r5Hom, r4Inv]
    rw [s2_hcomp_id2_split B g_1 g_2 (lift23 B m1),
        r_conj_hcomp_id_left B g_1
          (p := .cons g_2 (.cons a1_k (.cons c4 .nil)))
          (q := .cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil))))
          (r4Hom B g_2 b1_k b2_k b3_k) (r3Inv B g_2 a1_k c4)]
    have hR4 : r4Hom B g_2 b1_k b2_k b3_k = B.hcomp (B.id₂ g_2) (r3Hom B b1_k b2_k b3_k) := rfl
    have hR3I : r3Inv B g_2 a1_k c4 = B.hcomp (B.id₂ g_2) (r2Inv B a1_k c4) := rfl
    rw [hR4, hR3I,
        r_conj_hcomp_id_left B g_2
          (p := .cons a1_k (.cons c4 .nil))
          (q := .cons b1_k (.cons b2_k (.cons b3_k .nil)))
          (r3Hom B b1_k b2_k b3_k) (r2Inv B a1_k c4)]
    have hL : B.vcomp (r3Hom B b1_k b2_k b3_k) (B.vcomp (lift23 B m1) (r2Inv B a1_k c4)) = m1 := by
      dsimp only [lift23]; simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r3Hom B b1_k b2_k b3_k), r3_hom_inv, B.id_vcomp, r2_hom_inv, B.vcomp_id]
    rw [hL]
  have hC2 : B.vcomp (r5Hom B g_1 b1_fxk g_2' b2_k b3_k) (B.vcomp R2 (r5Inv B g_1 g_2 b1_k b2_k b3_k)) =
      B.hcomp (B.id₂ g_1)
        (B.vcomp (B.assocHom b1_fxk g_2' (B.comp₁ b2_k b3_k))
          (B.vcomp (B.hcomp y2b (B.id₂ (B.comp₁ b2_k b3_k))) (B.assocInv g_2 b1_k (B.comp₁ b2_k b3_k)))) := by
    dsimp only [R2, r5Hom, r5Inv]
    rw [r_conj_hcomp_id_left B g_1
          (p := .cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil))))
          (q := .cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))
          (r4Hom B b1_fxk g_2' b2_k b3_k) (r4Inv B g_2 b1_k b2_k b3_k),
        r4_conj_hcomp_lift2_id2 B b2_k b3_k y2b]
  have hC3' : B.vcomp (r5Hom B g_1 b1_fxk b2_k' g_2'' b3_k) (B.vcomp R3' (r5Inv B g_1 b1_fxk g_2' b2_k b3_k)) =
      B.hcomp (B.id₂ g_1) (B.hcomp (B.id₂ b1_fxk)
        (B.vcomp (B.assocHom b2_k' g_2'' b3_k) (B.vcomp (B.hcomp q1_nat (B.id₂ b3_k)) (B.assocInv g_2' b2_k b3_k)))) := by
    dsimp only [R3', r5Hom, r5Inv]
    rw [s2_hcomp_id2_split B g_1 b1_fxk (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil))),
        r_conj_hcomp_id_left B g_1
          (p := .cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))
          (q := .cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
          (r4Hom B b1_fxk b2_k' g_2'' b3_k) (r4Inv B b1_fxk g_2' b2_k b3_k)]
    have hR4 : r4Hom B b1_fxk b2_k' g_2'' b3_k = B.hcomp (B.id₂ b1_fxk) (r3Hom B b2_k' g_2'' b3_k) := rfl
    have hR4I : r4Inv B b1_fxk g_2' b2_k b3_k = B.hcomp (B.id₂ b1_fxk) (r3Inv B g_2' b2_k b3_k) := rfl
    rw [hR4, hR4I,
        r_conj_hcomp_id_left B b1_fxk
          (p := .cons g_2' (.cons b2_k (.cons b3_k .nil)))
          (q := .cons b2_k' (.cons g_2'' (.cons b3_k .nil)))
          (r3Hom B b2_k' g_2'' b3_k) (r3Inv B g_2' b2_k b3_k),
        r3_conj_hcomp_lift2_id B b3_k q1_nat]
  have hC4' : B.vcomp (r5Hom B b1 g_1' b2_k' g_2'' b3_k) (B.vcomp R4' (r5Inv B g_1 b1_fxk b2_k' g_2'' b3_k)) =
      B.vcomp (B.assocHom b1 g_1' (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k)))
        (B.vcomp (B.hcomp natInv_b (B.id₂ (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k))))
          (B.assocInv g_1 b1_fxk (B.comp₁ b2_k' (B.comp₁ g_2'' b3_k)))) :=
    r5_conj_hcomp_lift2_id3 B b2_k' g_2'' b3_k natInv_b
  have hC5 : B.vcomp (r5Hom B b1 b2 g_1'' g_2'' b3_k) (B.vcomp R5 (r5Inv B b1 g_1' b2_k' g_2'' b3_k)) =
      B.hcomp (B.id₂ b1)
        (B.vcomp (B.assocHom b2 g_1'' (B.comp₁ g_2'' b3_k))
          (B.vcomp (B.hcomp ψ_y2a (B.id₂ (B.comp₁ g_2'' b3_k))) (B.assocInv g_1' b2_k' (B.comp₁ g_2'' b3_k)))) := by
    dsimp only [R5, r5Hom, r5Inv]
    rw [r_conj_hcomp_id_left B b1
          (p := .cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
          (q := .cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))
          (r4Hom B b2 g_1'' g_2'' b3_k) (r4Inv B g_1' b2_k' g_2'' b3_k),
        r4_conj_hcomp_lift2_id2 B g_2'' b3_k ψ_y2a]
  have hC6 : B.vcomp (r4Hom B b1 b2 b3 a3) (B.vcomp R6 (r5Inv B b1 b2 g_1'' g_2'' b3_k)) =
      B.hcomp (B.id₂ b1) (B.hcomp (B.id₂ b2) (T.pentHom g₁ f₁ x k)) := by
    dsimp only [R6, r4Hom, r5Inv]
    rw [s2_hcomp_id2_split B b1 b2 (lift32 B (T.pentHom g₁ f₁ x k)),
        r_conj_hcomp_id_left B b1
          (p := .cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))
          (q := .cons b2 (.cons b3 (.cons a3 .nil)))
          (r3Hom B b2 b3 a3) (r4Inv B b2 g_1'' g_2'' b3_k)]
    have hR3 : r3Hom B b2 b3 a3 = B.hcomp (B.id₂ b2) (r2Hom B b3 a3) := rfl
    have hR4I : r4Inv B b2 g_1'' g_2'' b3_k = B.hcomp (B.id₂ b2) (r3Inv B g_1'' g_2'' b3_k) := rfl
    rw [hR3, hR4I,
        r_conj_hcomp_id_left B b2
          (p := .cons g_1'' (.cons g_2'' (.cons b3_k .nil)))
          (q := .cons b3 (.cons a3 .nil))
          (r2Hom B b3 a3) (r3Inv B g_1'' g_2'' b3_k)]
    have hL : B.vcomp (r2Hom B b3 a3) (B.vcomp (lift32 B (T.pentHom g₁ f₁ x k)) (r3Inv B g_1'' g_2'' b3_k)) =
        T.pentHom g₁ f₁ x k := by
      dsimp only [lift32]; simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r2Hom B b3 a3), r2_hom_inv, B.id_vcomp, r3_hom_inv, B.vcomp_id]
    rw [hL]
  exact hSplitR.trans
    ((congr (congrArg B.vcomp hC6)
      (congr (congrArg B.vcomp hC5)
        (congr (congrArg B.vcomp hC4')
          (congr (congrArg B.vcomp hC3')
            (congr (congrArg B.vcomp hC2) hC1))))).trans
      (yonedaCompNat_pert_rhs_lem T β α x k))

set_option maxHeartbeats 400000 in
/-- Pointwise perturbation equation for `yonedaCompNatRaw`. -/
private theorem yonedaCompNatRaw_pert (T : GPSTricategory) {a b c z' z : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂)
    (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let S := strictifyBicat (T.hom z' c)
    S.vcomp
      (S.hcomp ((yonedaCompNat_app T β α z').app (T.comp₁ x k))
        (S.id₂ (((y₁ T (T.comp₁ g₁ f₁)).nat k).app x)))
      ((((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))).nat k).app x) =
    S.vcomp
      ((((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).nat k).app x)
      (S.hcomp (S.id₂ ((((y₁ T g₂).comp (y₁ T f₂)).nat k).app x))
        ((strictifyMap (gpsCompR T z' z c k)).mapHom2 ((yonedaCompNat_app T β α z).app x))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  let P := gpsCompR T z' z c k
  let b1 := T.comp₂ β (T.id₂ (T.comp₁ f₂ (T.comp₁ x k)))
  let b2 := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
  let b3 := T.assoc₂ g₁ f₁ (T.comp₁ x k)
  let a3 := T.assoc₂ (T.comp₁ g₁ f₁) x k
  let a1 := T.assoc₂ g₂ f₂ (T.comp₁ x k)
  let a2 := T.comp₂ (T.comp₂ β α) (T.id₂ (T.comp₁ x k))
  let u := T.assoc₂ (T.comp₁ g₂ f₂) x k
  let c4 := T.comp₂ (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.id₂ k)
  let b1_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
  let b2_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
  let b3_z := T.assoc₂ g₁ f₁ x
  let b1_fxk := T.comp₂ β (T.id₂ (T.comp₁ (T.comp₁ f₂ x) k))
  let b1_k := T.comp₂ b1_z (T.id₂ k)
  let b2_k := T.comp₂ b2_z (T.id₂ k)
  let b3_k := T.comp₂ b3_z (T.id₂ k)
  let b2_k' := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))
  let g_1 := T.comp₂ (T.id₂ g₂) (T.assoc₂ f₂ x k)
  let g_1' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₂ x k)
  let g_1'' := T.comp₂ (T.id₂ g₁) (T.assoc₂ f₁ x k)
  let g_2 := T.assoc₂ g₂ (T.comp₁ f₂ x) k
  let g_2' := T.assoc₂ g₁ (T.comp₁ f₂ x) k
  let g_2'' := T.assoc₂ g₁ (T.comp₁ f₁ x) k
  let a1_k := T.comp₂ (T.assoc₂ g₂ f₂ x) (T.id₂ k)
  let u3 := T.comp₂ β (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
  let M_split_k : B.Hom2 (T.comp₂ (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)) (B.comp₁ b1_k b2_k) :=
    B.vcomp (P.mapCompInv b1_z b2_z) (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))
  let M_u3Inv : B.Hom2 u3 (B.comp₁ b1 b2) :=
    B.vcomp (gpsComp2Split T β (T.comp₂ α (T.id₂ (T.comp₁ x k))))
      (T.comp₃ ((T.hom b c).id₂ β)
        (T.comp₃ ((T.hom a b).id₂ α) ((T.comp z' z a).mapIdInv (x, k))))
  let c2R := T.comp2NatR (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x)
    (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) (T.id₂ k)
    ((T.assoc z a b c).toFun.natHom (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
  let y2b : B.Hom2 (B.comp₁ g_2 b1_k) (B.comp₁ b1_fxk g_2') :=
    (y2NatMod T z' z b c β k).app (T.comp₁ f₂ x)
  let q1_nat : B.Hom2 (B.comp₁ g_2' b2_k) (B.comp₁ b2_k' g_2'') :=
    (T.assoc z' z b c).toFun.natHom
      (a := ((g₁, T.comp₁ f₁ x), k)) (b := ((g₁, T.comp₁ f₂ x), k))
      ((T.id₂ g₁, T.comp₂ α (T.id₂ x)), T.id₂ k)
  let natInv_b : B.Hom2 (B.comp₁ g_1 b1_fxk) (B.comp₁ b1 g_1') :=
    (gpsCompL₂ T z' b c β).natInv (T.assoc₂ f₂ x k)
  let ψ_y2a := T.comp2NatL (T.assoc₂ f₁ x k) (T.assoc₂ f₂ x k) (T.id₂ g₁)
    (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.id₂ (T.comp₁ x k)))
    ((y2NatMod T z' z a b α k).app x)
  let L3 : S.Hom2 (.cons a1 (.cons a2 (.cons a3 .nil))) (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
    S.hcomp (lift23 B (yonedaCompNatBicat T z' β α (T.comp₁ x k))) (S.id₂ (.cons a3 .nil))
  let L2 : S.Hom2 (.cons a1 (.cons u (.cons c4 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (lift2 B ((y2NatMod T z' z a c (T.comp₂ β α) k).app x))
  let L1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil)))) (.cons a1 (.cons u (.cons c4 .nil))) :=
    S.hcomp (lift32 B (T.pentHom g₂ f₂ x k)) (S.id₂ (.cons c4 .nil))
  let m1 := B.vcomp (B.assocHom b1_k b2_k b3_k) (B.vcomp (B.hcomp M_split_k (B.id₂ b3_k)) c2R)
  let R1 : S.Hom2 (.cons g_1 (.cons g_2 (.cons a1_k (.cons c4 .nil))))
                  (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 (.cons g_2 .nil))) (lift23 B m1)
  let R2 : S.Hom2 (.cons g_1 (.cons g_2 (.cons b1_k (.cons b2_k (.cons b3_k .nil)))))
                  (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 .nil)) (S.hcomp (lift2 B y2b) (S.id₂ (.cons b2_k (.cons b3_k .nil))))
  let R3' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons g_2' (.cons b2_k (.cons b3_k .nil)))))
                   (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons g_1 (.cons b1_fxk .nil))) (S.hcomp (lift2 B q1_nat) (S.id₂ (.cons b3_k .nil)))
  let R4' : S.Hom2 (.cons g_1 (.cons b1_fxk (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                   (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (lift2 B natInv_b) (S.id₂ (.cons b2_k' (.cons g_2'' (.cons b3_k .nil))))
  let R5 : S.Hom2 (.cons b1 (.cons g_1' (.cons b2_k' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil))))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (S.hcomp (lift2 B ψ_y2a) (S.id₂ (.cons g_2'' (.cons b3_k .nil))))
  let R6 : S.Hom2 (.cons b1 (.cons b2 (.cons g_1'' (.cons g_2'' (.cons b3_k .nil)))))
                  (.cons b1 (.cons b2 (.cons b3 (.cons a3 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 (.cons b2 .nil))) (lift32 B (T.pentHom g₁ f₁ x k))
  have hTheta :
      ((((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))).nat k).app x) = S.vcomp L2 L1 := by
    rw [diag2_vcomp_nat_app (Δ := gpsDiagData T) (binCompRaw T g₂ f₂) (y₂ T (T.comp₂ β α)) k x rfl rfl rfl]
    rw [y2_nat_app T z' z a c (T.comp₂ β α) k x]
    exact s2_vcomp_eqToHom₂_3' S rfl rfl rfl L2 L1
  have hStep1_raw :
      S.hcomp (S.id₂ ((((y₁ T g₂).comp (y₁ T f₂)).nat k).app x))
        ((strictifyMap P).mapHom2 ((yonedaCompNat_app T β α z).app x)) = R1 := by
    change S.hcomp (S.id₂ (.cons g_1 (.cons g_2 .nil)))
      ((strictifyMap P).mapHom2 (lift23 (T.hom z c) (yonedaCompNatBicat T z β α x))) = R1
    rw [strictifyMap_lift23 P (yonedaCompNatBicat T z β α x), yonedaCompNat_pert_step1_lem T β α x k]
    rfl
  have hEta_raw :
      ((((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)).nat k).app x) =
      S.vcomp R6 (S.vcomp R5 (S.vcomp R4' (S.vcomp R3' R2))) :=
    yonedaCompNatRaw_pert_eta T β α k x
  have hMidConj :
      B.vcomp (r4Hom B b1 b2 b3 a3)
        (B.vcomp (S.vcomp L3 (S.vcomp L2 L1)) (r4Inv B g_1 g_2 a1_k c4)) =
      B.vcomp (r4Hom B b1 b2 b3 a3)
        (B.vcomp (S.vcomp (S.vcomp R6 (S.vcomp R5 (S.vcomp R4' (S.vcomp R3' R2)))) R1)
          (r4Inv B g_1 g_2 a1_k c4)) := by
    refine (yonedaCompNatRaw_pert_lhs_conj T β α k x).trans (Eq.trans ?_ (yonedaCompNatRaw_pert_rhs_conj T β α k x).symm)
    apply congrArg (B.vcomp (B.assocHom b1 b2 (B.comp₁ b3 a3)))
    apply congrArg (B.vcomp (B.hcomp M_u3Inv (B.id₂ (B.comp₁ b3 a3))))
    rw [← B.vcomp_assoc (T.pentTgtNat β α (T.id₂ x) (T.id₂ k)),
        ← B.vcomp_assoc (B.hcomp (B.id₂ u3) (T.pentHom g₁ f₁ x k))]
    apply congrArg (fun m => B.vcomp m _)
    exact (T.pent_nat β α (T.id₂ x) (T.id₂ k)).symm
  have hMid :
      S.vcomp L3 (S.vcomp L2 L1) =
      S.vcomp (S.vcomp R6 (S.vcomp R5 (S.vcomp R4' (S.vcomp R3' R2)))) R1 := by
    have h1 := congrArg (fun m => B.vcomp (r4Inv B b1 b2 b3 a3) (B.vcomp m (r4Hom B g_1 g_2 a1_k c4))) hMidConj
    simp only [← B.vcomp_assoc, r4_inv_hom, B.id_vcomp] at h1
    simp only [B.vcomp_assoc, r4_inv_hom, B.vcomp_id] at h1
    exact h1
  exact (congrArg (S.vcomp L3) hTheta).trans
    (hMid.trans (congr (congrArg S.vcomp hEta_raw.symm) hStep1_raw.symm))

/-- Raw `Diag3Cell` witnessing pseudonaturality of `binCompRaw` along `(β, α)`. -/
def yonedaCompNatRaw (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    Diag3Cell
      ((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α)))
      ((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
        (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁)) where
  app z := yonedaCompNat_app T β α z
  pert k := Strict2Mod.ext fun x => yonedaCompNatRaw_pert T β α k x

/-- Inverse raw `Diag3Cell` witnessing pseudonaturality of `binCompRaw` along `(β, α)`. -/
def yonedaCompNatRawInv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    Diag3Cell
      ((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
        (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁))
      ((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))) :=
  diag3CellInv (yonedaCompNatRaw T β α) (yonedaCompNatInv_app T β α)
    (fun z => Strict2Mod.ext fun x =>
      lift32_lift23 (T.hom z c) (yonedaCompNatBicatInv T z β α x) (yonedaCompNatBicat T z β α x)
        (yonedaCompNatBicat_inv_hom T z β α x))
    (fun z => Strict2Mod.ext fun x =>
      lift23_lift32 (T.hom z c) (yonedaCompNatBicatInv T z β α x) (yonedaCompNatBicat T z β α x)
        (yonedaCompNatBicat_hom_inv T z β α x))

end YonedaCompNat

section YonedaCompLift

/-! ### Generic `s2TransportHom` / `s2TransportHom2` and `GrayCategory` Whiskering Helpers -/

theorem s2TransportHom_trans (C : Strict2Cat)
    {a a' a'' b b' b'' : C.Obj}
    (ha₁ : a' = a) (hb₁ : b' = b) (ha₂ : a'' = a') (hb₂ : b'' = b')
    (f : C.Hom a b) :
    s2TransportHom C ha₂ hb₂ (s2TransportHom C ha₁ hb₁ f) =
      s2TransportHom C (ha₂.trans ha₁) (hb₂.trans hb₁) f := by
  cases ha₁; cases hb₁; cases ha₂; cases hb₂; rfl

theorem s2TransportHom2_trans (C : Strict2Cat)
    {a a' a'' b b' b'' : C.Obj}
    (ha₁ : a' = a) (hb₁ : b' = b) (ha₂ : a'' = a') (hb₂ : b'' = b')
    {f g : C.Hom a b} (Φ : C.Hom2 f g) :
    s2TransportHom2 C ha₂ hb₂ (s2TransportHom2 C ha₁ hb₁ Φ) =
      C.vcomp (C.eqToHom₂ (s2TransportHom_trans C ha₁ hb₁ ha₂ hb₂ g).symm)
        (C.vcomp (s2TransportHom2 C (ha₂.trans ha₁) (hb₂.trans hb₁) Φ)
                 (C.eqToHom₂ (s2TransportHom_trans C ha₁ hb₁ ha₂ hb₂ f))) := by
  cases ha₁; cases hb₁; cases ha₂; cases hb₂
  change Φ = C.vcomp (C.id₂ g) (C.vcomp Φ (C.id₂ f))
  rw [C.id_vcomp, C.vcomp_id]

theorem s2TransportHom_comp₁ (C : Strict2Cat)
    {a a' b b' c c' : C.Obj}
    (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (g : C.Hom b c) (f : C.Hom a b) :
    C.comp₁ (s2TransportHom C hb hc g) (s2TransportHom C ha hb f) =
      s2TransportHom C ha hc (C.comp₁ g f) := by
  cases ha; cases hb; cases hc; rfl

theorem s2TransportHom2_vcomp (C : Strict2Cat)
    {a a' b b' : C.Obj} (ha : a' = a) (hb : b' = b)
    {f g h : C.Hom a b} (Ψ : C.Hom2 g h) (Φ : C.Hom2 f g) :
    C.vcomp (s2TransportHom2 C ha hb Ψ) (s2TransportHom2 C ha hb Φ) =
      s2TransportHom2 C ha hb (C.vcomp Ψ Φ) := by
  cases ha; cases hb; rfl

theorem s2TransportHom2_id (C : Strict2Cat)
    {a a' b b' : C.Obj} (ha : a' = a) (hb : b' = b)
    (f : C.Hom a b) :
    s2TransportHom2 C ha hb (C.id₂ f) = C.id₂ (s2TransportHom C ha hb f) := by
  cases ha; cases hb; rfl

theorem s2TransportHom2_eqToHom₂ (C : Strict2Cat)
    {a a' b b' : C.Obj} (ha : a' = a) (hb : b' = b)
    {f g : C.Hom a b} (h : f = g) :
    s2TransportHom2 C ha hb (C.eqToHom₂ h) =
      C.eqToHom₂ (congrArg (s2TransportHom C ha hb) h) := by
  cases ha; cases hb; cases h; rfl

theorem s2TransportHom2_hcomp (C : Strict2Cat)
    {a a' b b' c c' : C.Obj}
    (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (Ψ : C.Hom2 g₁ g₂) (Φ : C.Hom2 f₁ f₂) :
    C.hcomp (s2TransportHom2 C hb hc Ψ) (s2TransportHom2 C ha hb Φ) =
      C.vcomp (C.eqToHom₂ (s2TransportHom_comp₁ C ha hb hc g₂ f₂).symm)
        (C.vcomp (s2TransportHom2 C ha hc (C.hcomp Ψ Φ))
                 (C.eqToHom₂ (s2TransportHom_comp₁ C ha hb hc g₁ f₁))) := by
  cases ha; cases hb; cases hc
  change C.hcomp Ψ Φ = C.vcomp (C.id₂ (C.comp₁ g₂ f₂)) (C.vcomp (C.hcomp Ψ Φ) (C.id₂ (C.comp₁ g₁ f₁)))
  rw [C.id_vcomp, C.vcomp_id]

theorem s2TransportHom_of_eqToHom₁ (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b) {f : C.Hom a b} {g : C.Hom a' b'}
    (h : C.comp₁ (C.eqToHom₁ hb) g = C.comp₁ f (C.eqToHom₁ ha)) :
    g = s2TransportHom C ha hb f := by
  cases ha; cases hb
  change C.comp₁ (C.id₁ b) g = C.comp₁ f (C.id₁ a) at h
  rw [C.id_comp₁, C.comp₁_id] at h
  exact h

theorem s2TransportHom_of_eqToHom₁_symm (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') {f : C.Hom a b} {g : C.Hom a' b'}
    (h : C.comp₁ (C.eqToHom₁ hb) f = C.comp₁ g (C.eqToHom₁ ha)) :
    g = s2TransportHom C ha.symm hb.symm f := by
  cases ha; cases hb
  change C.comp₁ (C.id₁ b) f = C.comp₁ g (C.id₁ a) at h
  rw [C.id_comp₁, C.comp₁_id] at h
  exact h.symm

theorem s2TransportHom2_of_eqToHom₁ (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f₁ f₂ : C.Hom a b} {g₁ g₂ : C.Hom a' b'}
    (Φ : C.Hom2 f₁ f₂) (Ψ : C.Hom2 g₁ g₂)
    (h₁ : C.comp₁ (C.eqToHom₁ hb) g₁ = C.comp₁ f₁ (C.eqToHom₁ ha))
    (h₂ : C.comp₁ (C.eqToHom₁ hb) g₂ = C.comp₁ f₂ (C.eqToHom₁ ha))
    (H : C.vcomp (C.eqToHom₂ h₂) (C.whiskerL (C.eqToHom₁ hb) Ψ) =
         C.vcomp (C.whiskerR Φ (C.eqToHom₁ ha)) (C.eqToHom₂ h₁)) :
    Ψ = C.vcomp (C.eqToHom₂ (s2TransportHom_of_eqToHom₁ C ha hb h₂).symm)
          (C.vcomp (s2TransportHom2 C ha hb Φ)
                   (C.eqToHom₂ (s2TransportHom_of_eqToHom₁ C ha hb h₁))) := by
  cases ha; cases hb
  have h₁' : g₁ = f₁ := s2TransportHom_of_eqToHom₁ C rfl rfl h₁
  have h₂' : g₂ = f₂ := s2TransportHom_of_eqToHom₁ C rfl rfl h₂
  subst h₁'; subst h₂'
  have h₁0 : C.comp₁ (C.id₁ b) g₁ = C.comp₁ g₁ (C.id₁ a) := h₁
  have h₂0 : C.comp₁ (C.id₁ b) g₂ = C.comp₁ g₂ (C.id₁ a) := h₂
  have H0 : C.vcomp (C.eqToHom₂ h₂0) (C.whiskerL (C.id₁ b) Ψ) =
      C.vcomp (C.whiskerR Φ (C.id₁ a)) (C.eqToHom₂ h₁0) := H
  have hL : C.whiskerL (C.id₁ b) Ψ =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ g₂).symm)
        (C.vcomp Ψ (C.eqToHom₂ (C.id_comp₁ g₁))) := by
    have hnat := (Bicategory.ofStrict2Cat C).leftUnitor_natural Ψ
    change C.vcomp Ψ (C.eqToHom₂ (C.id_comp₁ g₁)) =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ g₂)) (C.whiskerL (C.id₁ b) Ψ) at hnat
    have h' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ g₂).symm)) hnat.symm
    rw [← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
    exact h'
  have hR : C.whiskerR Φ (C.id₁ a) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id g₂).symm)
        (C.vcomp Φ (C.eqToHom₂ (C.comp₁_id g₁))) := by
    have hnat := (Bicategory.ofStrict2Cat C).rightUnitor_natural Φ
    change C.vcomp Φ (C.eqToHom₂ (C.comp₁_id g₁)) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id g₂)) (C.whiskerR Φ (C.id₁ a)) at hnat
    have h' := congrArg (C.vcomp (C.eqToHom₂ (C.comp₁_id g₂).symm)) hnat.symm
    rw [← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
    exact h'
  rw [hL, hR] at H0
  have H' := congrArg (fun m => C.vcomp (C.eqToHom₂ (C.comp₁_id g₂))
      (C.vcomp m (C.eqToHom₂ (C.id_comp₁ g₁).symm))) H0
  simp only [C.vcomp_assoc] at H'
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id g₂)) (C.eqToHom₂ h₂0),
      Strict2Cat.vcomp_eqToHom₂_eq,
      ← C.vcomp_assoc (C.eqToHom₂ _) (C.eqToHom₂ (C.id_comp₁ g₂).symm),
      Strict2Cat.vcomp_eqToHom₂_eq,
      Strict2Cat.vcomp_eqToHom₂_eq,
      ← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id g₂)) (C.eqToHom₂ (C.comp₁_id g₂).symm),
      Strict2Cat.vcomp_eqToHom₂_cancel_right, C.id_vcomp,
      ← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id g₁)),
      Strict2Cat.vcomp_eqToHom₂_eq,
      Strict2Cat.vcomp_eqToHom₂_eq] at H'
  change C.vcomp (C.id₂ g₂) (C.vcomp Ψ (C.id₂ g₁)) = C.vcomp Φ (C.id₂ g₁) at H'
  rw [C.id_vcomp, C.vcomp_id, C.vcomp_id] at H'
  change Ψ = C.vcomp (C.id₂ g₂) (C.vcomp Φ (C.id₂ g₁))
  rw [C.id_vcomp, C.vcomp_id]
  exact H'

theorem s2_conj_transport_inv_hom (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b)
    {f g : C.Hom a b} {f' g' : C.Hom a' b'}
    (hf : f' = s2TransportHom C ha hb f) (hg : g' = s2TransportHom C ha hb g)
    (Φ : C.Hom2 f g) (Ψ : C.Hom2 g f) (hInv : C.vcomp Ψ Φ = C.id₂ f) :
    C.vcomp
      (C.vcomp (C.eqToHom₂ hf.symm) (C.vcomp (s2TransportHom2 C ha hb Ψ) (C.eqToHom₂ hg)))
      (C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp (s2TransportHom2 C ha hb Φ) (C.eqToHom₂ hf))) =
      C.id₂ f' := by
  cases ha; cases hb
  dsimp only [s2TransportHom, s2TransportHom2] at hf hg ⊢
  subst hf; subst hg
  change C.vcomp (C.vcomp (C.id₂ f') (C.vcomp Ψ (C.id₂ g')))
                 (C.vcomp (C.id₂ g') (C.vcomp Φ (C.id₂ f'))) = C.id₂ f'
  simp only [C.id_vcomp, C.vcomp_id, hInv]

/-! ### Fast `st T` Unfolding Lemmas (avoiding subtype proof-field reduction) -/

theorem eval1G_comp_eq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) (p : (st T).Hom₁ a b) :
    eval1G T ((st T).comp₁ q p) = (eval1G T q).comp (eval1G T p) := by
  induction q with
  | nil => exact (Diag1Cell.id_comp (eval1G T p)).symm
  | cons h q' ih =>
    exact (congrArg (Diag1Cell.comp (y₁ T h)) ih).trans
      (Diag1Cell.comp_assoc (y₁ T h) (eval1G T q') (eval1G T p)).symm

theorem st_comp₁_val (T : GPSTricategory) {a b : T.Obj} {p q r : (st T).Hom₁ a b}
    (η : (st T).Hom₂ q r) (θ : (st T).Hom₂ p q) :
    @Eq (((diagramGray (gpsDiagData T)).hom a b).Hom (eval1G T p) (eval1G T r))
      ((((st T).hom a b).comp₁ η θ).1)
      (((diagramGray (gpsDiagData T)).hom a b).comp₁ η.1 θ.1) := rfl

theorem st_vcomp_eq (T : GPSTricategory) {a b : T.Obj} {p q : (st T).Hom₁ a b}
    {θ η ζ : (st T).Hom₂ p q}
    (Ψ : ((st T).hom a b).Hom2 η ζ) (Φ : ((st T).hom a b).Hom2 θ η) :
    ((st T).hom a b).vcomp Ψ Φ =
      ((diagramGray (gpsDiagData T)).hom a b).vcomp Ψ Φ := rfl

theorem st_id₂_eq (T : GPSTricategory) {a b : T.Obj} {p q : (st T).Hom₁ a b}
    (θ : (st T).Hom₂ p q) :
    ((st T).hom a b).id₂ θ =
      ((diagramGray (gpsDiagData T)).hom a b).id₂ θ.1 := rfl

theorem st_hcomp_eq (T : GPSTricategory) {a b : T.Obj} {p q r : (st T).Hom₁ a b}
    {η₁ η₂ : (st T).Hom₂ q r} {θ₁ θ₂ : (st T).Hom₂ p q}
    (Ψ : ((st T).hom a b).Hom2 η₁ η₂) (Φ : ((st T).hom a b).Hom2 θ₁ θ₂) :
    ((st T).hom a b).hcomp Ψ Φ =
      ((diagramGray (gpsDiagData T)).hom a b).hcomp Ψ Φ := rfl

theorem st_eqToHom₂_eq (T : GPSTricategory) {a b : T.Obj} {p q : (st T).Hom₁ a b}
    {θ η : (st T).Hom₂ p q} (h : θ = η) :
    ((st T).hom a b).eqToHom₂ h =
      ((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

theorem st_whiskerR₂_val (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (β : (st T).Hom₂ q₁ q₂) (p : (st T).Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom (eval1G T ((st T).comp₁ q₁ p)) (eval1G T ((st T).comp₁ q₂ p)))
      (((st T).whiskerR₂ β p).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (eval1G_comp_eq T q₁ p) (eval1G_comp_eq T q₂ p)
        ((diagramGray (gpsDiagData T)).whiskerR₂ β.1 (eval1G T p))) := rfl

theorem st_whiskerL₂_val (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} (α : (st T).Hom₂ p₁ p₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom (eval1G T ((st T).comp₁ q p₁)) (eval1G T ((st T).comp₁ q p₂)))
      (((st T).whiskerL₂ q α).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        (eval1G_comp_eq T q p₁) (eval1G_comp_eq T q p₂)
        ((diagramGray (gpsDiagData T)).whiskerL₂ (eval1G T q) α.1)) := rfl

theorem gray_whiskerR₂_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂) {f₁ f₂ : G.Hom₁ a b} (hf : f₁ = f₂) :
    G.whiskerR₂ β f₁ =
      s2TransportHom (G.hom a c) (congrArg (G.comp₁ g₁) hf) (congrArg (G.comp₁ g₂) hf)
        (G.whiskerR₂ β f₂) := by
  cases hf; rfl

/-- In any `GrayCategory`, right-whiskering `(β ▷ id_b)` by `(f • id_a)` is transported
from `((β ▷ f) ▷ id_a)`. -/
theorem gray_whiskerR₂_id_whiskerR₂ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    G.whiskerR₂ (G.whiskerR₂ β (G.id₁ b)) (G.comp₁ f (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₁) (G.id_comp₁ (G.comp₁ f (G.id₁ a)))).trans
            (G.assoc₁ g₁ f (G.id₁ a)).symm))
        ((G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f (G.id₁ a))).trans
          ((congrArg (G.comp₁ g₂) (G.id_comp₁ (G.comp₁ f (G.id₁ a)))).trans
            (G.assoc₁ g₂ f (G.id₁ a)).symm))
        (G.whiskerR₂ (G.whiskerR₂ β f) (G.id₁ a)) := by
  have h1 := s2TransportHom_of_eqToHom₁ (G.hom a c)
    (G.assoc₁ g₁ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.assoc₁ g₂ (G.id₁ b) (G.comp₁ f (G.id₁ a)))
    (G.whiskerR_comp₂ β (G.id₁ b) (G.comp₁ f (G.id₁ a)))
  have h2 := gray_whiskerR₂_eq G β (G.id_comp₁ (G.comp₁ f (G.id₁ a)))
  have h3 := s2TransportHom_of_eqToHom₁_symm (G.hom a c)
    (G.assoc₁ g₁ f (G.id₁ a)) (G.assoc₁ g₂ f (G.id₁ a))
    (G.whiskerR_comp₂ β f (G.id₁ a))
  rw [h1, h2, h3, s2TransportHom_trans, s2TransportHom_trans]

/-- In any `GrayCategory`, left-whiskering `(α ▷ id_a)` by `(g • id_b)` is transported
from `((g ◁ α) ▷ id_a)`. -/
theorem gray_whiskerL₂_id_whiskerR₂ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    G.whiskerL₂ (G.comp₁ g (G.id₁ b)) (G.whiskerR₂ α (G.id₁ a)) =
      s2TransportHom (G.hom a c)
        ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₁ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a)))).trans
            (G.assoc₁ g f₁ (G.id₁ a)).symm))
        ((G.assoc₁ g (G.id₁ b) (G.comp₁ f₂ (G.id₁ a))).trans
          ((congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))).trans
            (G.assoc₁ g f₂ (G.id₁ a)).symm))
        (G.whiskerR₂ (G.whiskerL₂ g α) (G.id₁ a)) := by
  have h1 := s2TransportHom_of_eqToHom₁ (G.hom a c)
    (G.assoc₁ g (G.id₁ b) (G.comp₁ f₁ (G.id₁ a)))
    (G.assoc₁ g (G.id₁ b) (G.comp₁ f₂ (G.id₁ a)))
    (G.comp_whiskerL₂ g (G.id₁ b) (G.whiskerR₂ α (G.id₁ a)))
  have h2 : G.whiskerL₂ g (G.whiskerL₂ (G.id₁ b) (G.whiskerR₂ α (G.id₁ a))) =
      s2TransportHom (G.hom a c)
        (congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a))))
        (congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a))))
        (G.whiskerL₂ g (G.whiskerR₂ α (G.id₁ a))) := by
    have hid := G.id_whiskerL₂ (G.whiskerR₂ α (G.id₁ a))
    have hL := congrArg (G.whiskerL₂ g) hid
    simp only [G.whiskerL₂_comp, G.whiskerL₂_eqToHom₂] at hL
    exact s2TransportHom_of_eqToHom₁ (G.hom a c)
      (congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₁ (G.id₁ a))))
      (congrArg (G.comp₁ g) (G.id_comp₁ (G.comp₁ f₂ (G.id₁ a)))) hL
  have h3 := s2TransportHom_of_eqToHom₁_symm (G.hom a c)
    (G.assoc₁ g f₁ (G.id₁ a)) (G.assoc₁ g f₂ (G.id₁ a))
    (G.whisker_mid₂ g α (G.id₁ a))
  rw [h1, h2, h3, s2TransportHom_trans, s2TransportHom_trans]

/-- Source 2-cell equality lifting `(binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α))` into `(st T).hom a c`. -/
theorem yonedaComp_src_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g₁ f₁)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g₂).comp ((y₁ T f₂).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ (stBinCompTo T g₂ f₂) (y₂_st T (T.comp₂ β α))).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        rfl (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR ((binCompRaw T g₂ f₂).vcomp (y₂ T (T.comp₂ β α)))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let D := (diagramGray (gpsDiagData T)).hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let hA₂ := (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
  refine (st_comp₁_val T (stBinCompTo T g₂ f₂) (y₂_st T (T.comp₂ β α))).trans ?_
  have h1 : D.comp₁
      (s2TransportHom D rfl hA₂ (Diag2Cell.whiskerR (binCompRaw T g₂ f₂) id_a))
      (s2TransportHom D rfl rfl (Diag2Cell.whiskerR (y₂ T (T.comp₂ β α)) id_a)) =
      s2TransportHom D rfl hA₂
        (D.comp₁ (Diag2Cell.whiskerR (binCompRaw T g₂ f₂) id_a)
                 (Diag2Cell.whiskerR (y₂ T (T.comp₂ β α)) id_a)) :=
    s2TransportHom_comp₁ D rfl rfl hA₂ _ _
  exact h1.trans (congrArg (s2TransportHom D rfl hA₂)
    (Diag2Cell.whiskerR_vcomp (binCompRaw T g₂ f₂) (y₂ T (T.comp₂ β α)) id_a).symm)

/-- Target 2-cell equality lifting
`((y₂ T β ▷ y₁ T f₂) • (y₁ T g₁ ◁ y₂ T α)) • binCompRaw T g₁ f₁` into `(st T).hom a c`. -/
theorem yonedaComp_tgt_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          ((y₁ T (T.comp₁ g₁ f₁)).comp (Diag1Cell.id (gpsDiagData T) a))
          ((y₁ T g₂).comp ((y₁ T f₂).comp (Diag1Cell.id (gpsDiagData T) a))))
      ((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo T g₁ f₁)).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
        rfl (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR
          ((Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
            (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))).vcomp (binCompRaw T g₁ f₁))
          (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let hA₁₁ := (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₁) id_a).symm
  let hA₁₂ := (Diag1Cell.comp_assoc (y₁ T g₁) (y₁ T f₂) id_a).symm
  let hA₂₂ := (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
  have hR : @Eq (D.Hom _ _)
      (((st T).whiskerR₂ (y₂_st T β) (.cons f₂ .nil)).1)
      (s2TransportHom D hA₁₂ hA₂₂ (Diag2Cell.whiskerR (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂)) id_a)) :=
    (st_whiskerR₂_val T (y₂_st T β) (.cons f₂ .nil)).trans
      ((congrArg (s2TransportHom D _ _) (gray_whiskerR₂_id_whiskerR₂ G (y₂ T β) (y₁ T f₂))).trans
        (s2TransportHom_trans D _ _ _ _ _))
  have hL : @Eq (D.Hom _ _)
      (((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α)).1)
      (s2TransportHom D hA₁₁ hA₁₂ (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α)) id_a)) :=
    (st_whiskerL₂_val T (.cons g₁ .nil) (y₂_st T α)).trans
      ((congrArg (s2TransportHom D _ _) (gray_whiskerL₂_id_whiskerR₂ G (y₁ T g₁) (y₂ T α))).trans
        (s2TransportHom_trans D _ _ _ _ _))
  have hInter : @Eq (D.Hom _ _)
      (((st T).interSrc (y₂_st T β) (y₂_st T α)).1)
      (s2TransportHom D hA₁₁ hA₂₂
        (Diag2Cell.whiskerR (Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (y₁ T f₂))
          (Diag2Cell.whiskerL (y₁ T g₁) (y₂ T α))) id_a)) :=
    (st_comp₁_val T ((st T).whiskerR₂ (y₂_st T β) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α))).trans
      ((congr (congrArg D.comp₁ hR) hL).trans
        ((s2TransportHom_comp₁ D hA₁₁ hA₁₂ hA₂₂ _ _).trans
          (congrArg (s2TransportHom D hA₁₁ hA₂₂) (Diag2Cell.whiskerR_vcomp _ _ id_a).symm)))
  refine (st_comp₁_val T ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo T g₁ f₁)).trans ?_
  exact (congrArg (fun m => D.comp₁ m (stBinCompTo T g₁ f₁).1) hInter).trans
    ((s2TransportHom_comp₁ D rfl hA₁₁ hA₂₂ _ _).trans
      (congrArg (s2TransportHom D rfl hA₂₂) (Diag2Cell.whiskerR_vcomp _ _ id_a).symm))

/-- Lifted pseudonaturality 3-cell in `(st T).hom a c` for `yonedaCompInv`. -/
def yonedaCompNatHom (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a c).Hom2
      (((st T).hom a c).comp₁ (stBinCompTo T g₂ f₂) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo T g₁ f₁)) :=
  let D := (diagramGray (gpsDiagData T)).hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq T β α).symm)
    (D.vcomp
      (s2TransportHom2 D rfl (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
        (Diag3Cell.whiskerR (yonedaCompNatRaw T β α) id_a))
      (D.eqToHom₂ (yonedaComp_src_eq T β α)))

/-- Inverse lifted pseudonaturality 3-cell in `(st T).hom a c` for `yonedaCompInv`. -/
def yonedaCompNatInv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a c).Hom2
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo T g₁ f₁))
      (((st T).hom a c).comp₁ (stBinCompTo T g₂ f₂) (y₂_st T (T.comp₂ β α))) :=
  let D := (diagramGray (gpsDiagData T)).hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  D.vcomp (D.eqToHom₂ (yonedaComp_src_eq T β α).symm)
    (D.vcomp
      (s2TransportHom2 D rfl (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
        (Diag3Cell.whiskerR (yonedaCompNatRawInv T β α) id_a))
      (D.eqToHom₂ (yonedaComp_tgt_eq T β α)))

theorem yonedaCompNat_inv_hom (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a c).vcomp (yonedaCompNatInv T β α) (yonedaCompNatHom T β α) =
      ((st T).hom a c).id₂ _ := by
  refine (st_vcomp_eq T (yonedaCompNatInv T β α) (yonedaCompNatHom T β α)).trans
    (Eq.trans ?_ (st_id₂_eq T _).symm)
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  have hRaw : Diag3Cell.vcomp (yonedaCompNatRawInv T β α) (yonedaCompNatRaw T β α) = Diag3Cell.id _ :=
    Diag3Cell.ext fun z => Strict2Mod.ext fun x =>
      lift32_lift23 (T.hom z c) (yonedaCompNatBicatInv T z β α x) (yonedaCompNatBicat T z β α x)
        (yonedaCompNatBicat_inv_hom T z β α x)
  exact s2_conj_transport_inv_hom D rfl
    (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
    (yonedaComp_src_eq T β α) (yonedaComp_tgt_eq T β α)
    (Diag3Cell.whiskerR (yonedaCompNatRaw T β α) id_a)
    (Diag3Cell.whiskerR (yonedaCompNatRawInv T β α) id_a)
    ((G.whiskerR₃_vcomp (yonedaCompNatRawInv T β α) (yonedaCompNatRaw T β α) id_a).symm.trans
      ((congrArg (fun m => G.whiskerR₃ m id_a) hRaw).trans (G.whiskerR₃_id _ id_a)))

theorem yonedaCompNat_hom_inv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a c).vcomp (yonedaCompNatHom T β α) (yonedaCompNatInv T β α) =
      ((st T).hom a c).id₂ _ := by
  refine (st_vcomp_eq T (yonedaCompNatHom T β α) (yonedaCompNatInv T β α)).trans
    (Eq.trans ?_ (st_id₂_eq T _).symm)
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  have hRaw : Diag3Cell.vcomp (yonedaCompNatRaw T β α) (yonedaCompNatRawInv T β α) = Diag3Cell.id _ :=
    Diag3Cell.ext fun z => Strict2Mod.ext fun x =>
      lift23_lift32 (T.hom z c) (yonedaCompNatBicatInv T z β α x) (yonedaCompNatBicat T z β α x)
        (yonedaCompNatBicat_hom_inv T z β α x)
  exact s2_conj_transport_inv_hom D rfl
    (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
    (yonedaComp_tgt_eq T β α) (yonedaComp_src_eq T β α)
    (Diag3Cell.whiskerR (yonedaCompNatRawInv T β α) id_a)
    (Diag3Cell.whiskerR (yonedaCompNatRaw T β α) id_a)
    ((G.whiskerR₃_vcomp (yonedaCompNatRaw T β α) (yonedaCompNatRawInv T β α) id_a).symm.trans
      ((congrArg (fun m => G.whiskerR₃ m id_a) hRaw).trans (G.whiskerR₃_id _ id_a)))

end YonedaCompLift

end TriDHTT
