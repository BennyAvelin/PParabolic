/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ReplacementRegularizedPowerMoments
public import PParabolic.Regularity.Degenerate.ReplacementFlux.HolderBound
public import PParabolic.Regularity.Degenerate.ReplacementFlux.FluxHolder
public import PParabolic.Regularity.Degenerate.ReplacementFlux.Smallness
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Comparison.DifferenceEnergy.Energy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.Necessity
theorem _root_.PParabolic.homogeneousReplacement_flux
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
            PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) ∧
        ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ)) ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
            0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) ∧
          essSup (fun t : ℝ => ∫ x in D, V (x,t)) (volume.restrict (Ioo b T)) ≤ S ∧
          (∫ y, ‖G y‖^(p.val-1)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
            C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
              S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨cs,Cj,Cj2,hcs,hCj,hCj2,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_replacement_with_regularized_power_moments n hn p hp2
  obtain ⟨c,hc,Hmargin⟩ := PParabolic.Regularity.Internal.Necessity.exists_regularization_smallness_margin cs (p.val-2) hcs (by linarith)
  let L := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < L := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  let C := Cj^(1/p.val)*Cj2^((p.val-1)/p.val)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hCj _) (Real.rpow_pos_of_pos hCj2 _)
  refine ⟨c,C,hc,hC,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy hsmall
  obtain ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw,hweak,hfi,hpo,hmass,hs0,hj1,hj2⟩ :=
    H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  refine ⟨v,hinit,hlat,⟨z,d,hE,heq⟩,V0,G0,hweak,?_,hpo,hmass,?_⟩
  · filter_upwards [hs0,hE.2.2.1] with t ht hsharev
    exact ht.1.trans hsharev
  · let D := PParabolic.euclideanBall (n := n) (4*R)
    let B := PParabolic.euclideanBall (n := n) (2*R)
    let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    have hBD : B ⊆ D := by intro x hx; change PParabolic.spatialLength x < 4*R; change PParabolic.spatialLength x < 2*R at hx; linarith
    have hle : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      Measure.prod_mono (Measure.restrict_mono hBD le_rfl) le_rfl
    have hv := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V0 (x,t.val) ∧ V0 (x,t.val) ≤ M := by
      filter_upwards [hs0,hr] with t ht hrt
      filter_upwards [ht.1,hrt] with x hx hxr
      rwa [hx]
    have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ M :=
      (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (fun _ => 0) (fun y => V0 (y.1,y.2.val)) aestronglyMeasurable_const hv
        (hsections.mono fun _ h => h.mono fun _ k => k.1)).and
      (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (fun y => V0 (y.1,y.2.val)) (fun _ => M) hv aestronglyMeasurable_const
        (hsections.mono fun _ h => h.mono fun _ k => k.2))
    have hS := (PParabolic.Regularity.Internal.Necessity.ae_raw_mass_of_essSup_bound p (PParabolic.Analysis.isBounded_euclideanBall _) hbt V0 G0 hraw M S
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hvr) hmass).1
    have hvol : 0 < (volume D).toReal := by
      simpa only [D,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (mul_pos (by norm_num : (0:ℝ)<4) hR)
    have hmargin := Hmargin R L (T-b) S (volume D).toReal hR hsmall
    have hexp : 0 < 1+(p.val-2)/L := by positivity
    have hfinal := PParabolic.Regularity.Internal.Necessity.le_of_eventually_shifted_mass_bound
      (∫ y, ‖G0 y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)
      (C*(T-b)^(1/L)) S (volume D).toReal (1+(p.val-2)/L) hexp ?_
    · exact hfinal
    · filter_upwards [hmargin.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with eps hsm heps
      have heps' : 0 < eps := heps
      let Se := S+eps*(volume D).toReal
      have hSe : 0 < Se := add_pos_of_nonneg_of_pos hS (mul_pos heps' hvol)
      obtain ⟨hi1,h1⟩ := hj1 eps heps' hsm.1.le
      obtain ⟨hi2,h2⟩ := hj2 eps heps' hsm.1.le
      have hvrB : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ M := ae_mono hle hvr
      have hvpos : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, 0 < V0 (y.1,y.2.val)+eps :=
        hvrB.mono fun _ h => by linarith [h.1]
      have htpos : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, 0 < y.2.val-b :=
        ae_of_all _ (fun y => sub_pos.mpr y.2.property.1)
      have e1 : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(-(1:ℝ)/2)*(V0 (y.1,y.2.val)+eps)^(p.val/2)) =
          (fun y => (V0 (y.1,y.2.val)+eps)^(p.val/2)*(y.2.val-b)^(-(1:ℝ)/2)) := by funext y; ring
      rw [e1] at hi1 h1
      obtain ⟨_,hholder⟩ := PParabolic.Regularity.Internal.Necessity.integral_flux_of_power_moments (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) p hp2
        (fun y => V0 (y.1,y.2.val)+eps) (fun y => y.2.val-b) (fun y => ‖G0 (y.1,y.2.val)‖)
        hvpos htpos (ae_of_all _ (fun _ => norm_nonneg _)) hi1 hi2
      have hn1 : 0 ≤ (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (V0 (y.1,y.2.val)+eps)^(p.val/2)*(y.2.val-b)^(-(1:ℝ)/2) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
        apply integral_nonneg_of_ae
        filter_upwards [hvpos,htpos] with y hy ht
        exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg ht.le _)
      have hn2 : 0 ≤ (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (V0 (y.1,y.2.val)+eps)^((p.val-2)/(2*(p.val-1))-1)*‖G0 (y.1,y.2.val)‖^p.val*(y.2.val-b)^(1/(2*(p.val-1))) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
        apply integral_nonneg_of_ae
        filter_upwards [hvpos,htpos] with y hy ht
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg ht.le _)
      have hflux := PParabolic.Regularity.Internal.Necessity.homogeneous_flux_of_moment_bounds n p hp2 (T-b) Se Cj Cj2 _ _ _
        (sub_pos.mpr hbt) hSe hCj.le hCj2.le hn1 hn2 h1 h2 hholder
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T (fun y => ‖G0 y‖^(p.val-1))] at hflux
      exact hflux
end Wiener.Necessity
