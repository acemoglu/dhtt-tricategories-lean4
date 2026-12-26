/-
  Kernel Axiom Audit for `dhtt-tricategories-lean4` (`TriDHTT`)
  Run via:
      lake env lean Audit.lean
  Verifies that every headline theorem depends solely on Lean's built-in
  `propext` (and `Quot.sound` for quotient-based syntactic models) —
  zero `sorryAx`, zero `Classical.choice`, zero custom axioms.
-/
import TriDHTT

-- Grading & Dependent Obstructions
#print axioms TriDHTT.Obstructions.obstruction_O1_surcharge_vs_strict_unit
#print axioms TriDHTT.Obstructions.obstruction_O2_surcharge_vs_weak_unitor_inverse
#print axioms TriDHTT.Obstructions.obstruction_O3_polarity_floor_vs_structural_inverse
#print axioms TriDHTT.obstruction_D1_no_symmetric_transport
#print axioms TriDHTT.obstruction_D2_non_trivial_interchanger

-- Syntactic Gray-Category, Irreversibility & Reification
#print axioms TriDHTT.dhttGrayCategory
#print axioms TriDHTT.GradedComputad3.degFunctor
#print axioms TriDHTT.Thermodynamics.acyclic_k1
#print axioms TriDHTT.Thermodynamics.irreversible_k1_weak
#print axioms TriDHTT.Thermodynamics.gen1_non_invertible
#print axioms TriDHTT.Thermodynamics.acyclic_k2
#print axioms TriDHTT.Thermodynamics.irreversible_k2_weak
#print axioms TriDHTT.Thermodynamics.gen2_non_invertible
#print axioms TriDHTT.Thermodynamics.irreversible_k3
#print axioms TriDHTT.Thermodynamics.gen3_non_invertible
#print axioms TriDHTT.Thermodynamics.groupoid_collapse_k4
#print axioms TriDHTT.Thermodynamics.reifyComputad

-- Koszul Non-Degeneracy (-1 ≠ +1)
#print axioms TriDHTT.GradedComputad3.superFunctor
#print axioms TriDHTT.NonDegeneracy.dirOdd_inter_sign
#print axioms TriDHTT.NonDegeneracy.dirOdd_interSrc_ne_interTgt
#print axioms TriDHTT.NonDegeneracy.dirOdd_inter_ne_even
#print axioms TriDHTT.NonDegeneracy.dirOdd_no_strict_factorization

-- Constructive Gray → Weak GPS Tricategory Embedding (TA1–TA5 + Modification Naturality)
#print axioms TriDHTT.GrayCategory.toGPSTricategory
#print axioms TriDHTT.dhttGPSTricategory
#print axioms TriDHTT.NonDegeneracy.dirOdd_gps_compositor_sign
#print axioms TriDHTT.NonDegeneracy.dirOdd_gps_compositor_ne_even

-- Display Maps (Pseudo-CwF), Pullback Substitution, Σ-Types, Covariant Fibrations, CosliceGray & Indexed Π-Types
#print axioms TriDHTT.StrictGrayFunctor.ext
#print axioms TriDHTT.GrayDisplay.weaken
#print axioms TriDHTT.TotalGray.toGPSTricategory
#print axioms TriDHTT.GrayDisplay.pullback
#print axioms TriDHTT.PullbackGray.idIso
#print axioms TriDHTT.PullbackGray.idIso_to_proj
#print axioms TriDHTT.PullbackGray.idIso_inv_proj
#print axioms TriDHTT.PullbackGray.compIso
#print axioms TriDHTT.PullbackGray.compIso_to_proj
#print axioms TriDHTT.PullbackGray.compIso_inv_proj
#print axioms TriDHTT.GraySection.subst
#print axioms TriDHTT.GraySection.subst_snd
#print axioms TriDHTT.GraySection.subst_id
#print axioms TriDHTT.GraySection.subst_id_inv
#print axioms TriDHTT.GraySection.subst_comp
#print axioms TriDHTT.GraySection.subst_comp_inv
#print axioms TriDHTT.GraySection.transportIdIso_subst
#print axioms TriDHTT.GraySection.transportCompIso_subst
#print axioms TriDHTT.SigmaGray.beta₁
#print axioms TriDHTT.SigmaGray.beta₂
#print axioms TriDHTT.SigmaGray.eta
#print axioms TriDHTT.CovariantGrayFibration.dirJ_factor
#print axioms TriDHTT.CovariantGrayFibration.dirJ_comp
#print axioms TriDHTT.CovariantGrayFibration.dirJ_uniq
#print axioms TriDHTT.CovariantGrayFibration.dirJ_beta_id
#print axioms TriDHTT.CovariantGrayFibration.dirJ_elim_factor
#print axioms TriDHTT.CovariantGrayFibration.dirJ_dep_elim
#print axioms TriDHTT.CovariantGrayFibration.dirJ_dep_over
#print axioms TriDHTT.CovariantGrayFibration.dirJ_dep_comp
#print axioms TriDHTT.CovariantGrayFibration.dirJ_dep_uniq
#print axioms TriDHTT.CovariantGrayFibration.dirJ_dep_beta
#print axioms TriDHTT.CovariantGrayFibration.sigma
#print axioms TriDHTT.CovariantGrayFibration.pullback
#print axioms TriDHTT.CovariantGrayFibration.weakenHigher
#print axioms TriDHTT.CosliceGray
#print axioms TriDHTT.cosliceFibration
#print axioms TriDHTT.cosliceTr₀_path
#print axioms TriDHTT.cosliceTr₂_id
#print axioms TriDHTT.cosliceTr₂_vcomp
#print axioms TriDHTT.cosliceTr₃_id
#print axioms TriDHTT.cosliceTr₃_vcomp
#print axioms TriDHTT.cosliceTr₃_hcomp
#print axioms TriDHTT.GrayPi.toGPSTricategory
#print axioms TriDHTT.GrayPi.beta
#print axioms TriDHTT.GrayPi.eta
#print axioms TriDHTT.PiSection.beta
#print axioms TriDHTT.PiSection.eta
#print axioms TriDHTT.pi_preserves_nondegeneracy

-- End-to-End Context-Indexed Dependent DHTT Soundness
#print axioms TriDHTT.DependentDHTT.interpCtxGPS
#print axioms TriDHTT.DependentDHTT.interpTyGPS
#print axioms TriDHTT.DependentDHTT.interpFib
#print axioms TriDHTT.DependentDHTT.dirOddDepSigmaGPS
#print axioms TriDHTT.DependentDHTT.homFromGPS
#print axioms TriDHTT.DependentDHTT.soundness_sigma_beta₁
#print axioms TriDHTT.DependentDHTT.soundness_sigma_beta₂
#print axioms TriDHTT.DependentDHTT.soundness_sigma_eta
#print axioms TriDHTT.DependentDHTT.soundness_pi_beta
#print axioms TriDHTT.DependentDHTT.soundness_pi_eta
#print axioms TriDHTT.DependentDHTT.soundness_dep_pi_beta
#print axioms TriDHTT.DependentDHTT.soundness_dirJ_beta_id
#print axioms TriDHTT.DependentDHTT.soundness_dirJ_dep_beta
#print axioms TriDHTT.DependentDHTT.soundness_coslice_transport_nontrivial
#print axioms TriDHTT.DependentDHTT.soundness_coslice_tr3_nontrivial
#print axioms TriDHTT.DependentDHTT.soundness_dependent_nondegeneracy

-- Strict-1-Cell / Σ-Natural-2-Cell Internal Hom (`GrayHom`) & Dependent Π-Types (`depPiDisplay`)
#print axioms TriDHTT.GrayHom.toGPSTricategory
#print axioms TriDHTT.GrayHom.evalPt
#print axioms TriDHTT.GrayHom.constFun
#print axioms TriDHTT.GrayHom.evalPt_constFun
#print axioms TriDHTT.GrayHom.postComp
#print axioms TriDHTT.GrayHom.curry
#print axioms TriDHTT.GrayHom.curry_evalPt
#print axioms TriDHTT.GrayHom.postComp_curry
#print axioms TriDHTT.depPiDisplay.toGPSTricategory
#print axioms TriDHTT.DepPiGray.lam
#print axioms TriDHTT.DepPiGray.appPt
#print axioms TriDHTT.DepPiGray.betaPt
#print axioms TriDHTT.DepPiGray.lam_snd
#print axioms TriDHTT.grayHom_preserves_nondegeneracy
#print axioms TriDHTT.depPi_preserves_nondegeneracy
#print axioms TriDHTT.DependentDHTT.dirOddDepPiCosliceGPS
#print axioms TriDHTT.DependentDHTT.soundness_internal_pi_betaPt
#print axioms TriDHTT.DependentDHTT.soundness_internal_pi_nondegeneracy

-- Constructive Bicategory Strictification & Biequivalences (GPS Coherence Milestones 1 & 2)
#print axioms TriDHTT.Biequivalence.id
#print axioms TriDHTT.Biequivalence.symm
#print axioms TriDHTT.strictifyBicat
#print axioms TriDHTT.bicatStrictifyEquiv

-- Weak Trihomomorphisms, Constructive Triequivalences & Indexed Strict 2-Category Gray-Category (GPS Coherence Milestone 3)
#print axioms TriDHTT.Trihomomorphism.id
#print axioms TriDHTT.Triequivalence.id
#print axioms TriDHTT.PsNat2Cat
#print axioms TriDHTT.indexedGray

-- Constructive GPS Tricategory Strictification (Stage 3)
#print axioms TriDHTT.st
#print axioms TriDHTT.stLocalBiequiv

-- Gray associativity reduction and pointwise Yoneda calculations
#print axioms TriDHTT.yonedaTrihomPre
#print axioms TriDHTT.yoneda_unit_coh
#print axioms TriDHTT.gray_assocCohLHS_unmate
#print axioms TriDHTT.gray_assocCohRHS_raw_nf
#print axioms TriDHTT.gray_assocCohRHS_unmate
#print axioms TriDHTT.gray_assoc_coh
#print axioms TriDHTT.yonedaK5_paths
#print axioms TriDHTT.yonedaAssocInterInv
#print axioms TriDHTT.yonedaAssocWhiskerR
#print axioms TriDHTT.yonedaAssocWhiskerL
#print axioms TriDHTT.yonedaAssocLift32
#print axioms TriDHTT.yonedaAssocMap32
#print axioms TriDHTT.yonedaAssocP1

-- Conditional assembly
#print axioms TriDHTT.yoneda_assoc_coh_of_eval
#print axioms TriDHTT.yonedaTrihomOfAssoc
#print axioms TriDHTT.gpsCoherenceOfAssoc
#print axioms TriDHTT.gpsCoherenceOfEval

-- Unconditional Constructive Converse GPS Coherence Theorem (GPSTricategory ≃ GrayCategory)
#print axioms TriDHTT.yonedaTrihom
#print axioms TriDHTT.gpsCoherence

-- Baez–Dolan Periodic Table (n = 3, k = 1, 2): Delooping & Braided Monoidal Emergence
#print axioms TriDHTT.Frontier.oneObj_strictifies_to_grayMonoid
#print axioms TriDHTT.Frontier.grayLoop2Braided
#print axioms TriDHTT.Frontier.gpsLoop2Braided
#print axioms TriDHTT.Frontier.oneObjOne1Cell_braided
#print axioms TriDHTT.Frontier.BraidPhase.braidPhase_inter_ne_inv
#print axioms TriDHTT.Frontier.BraidPhase.braidPhase_not_symmetric
