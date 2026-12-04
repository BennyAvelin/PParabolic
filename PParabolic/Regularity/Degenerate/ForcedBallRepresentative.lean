/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

import PParabolic.Regularity.Degenerate.InteriorContinuity
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff

/-! A bounded continuous representative on a finite open forced cylinder. -/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PParabolic.Regularity.Internal.LocalEnergy.Degenerate

/-- (manuscript, `full:degenerate-continuity`). The signed forced interior representative theorem
applies to the original energy and equation data. Its cylinder-subtype output is extended by
zero outside the open cylinder; continuity and the closed bound are asserted only inside that
cylinder. -/
theorem exists_continuousOn_representative_of_raw_forced_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {R b T M : ℝ} (hR : 0 < R) (hbt : b < T) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p
      (PParabolic.euclideanBall R) b T U G)
    (hraw : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      (PParabolic.euclideanBall R) b T U f G)
    (hf : MemLp f ⊤
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T))
    (hUbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ∧
      V =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] U ∧
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, |V z| ≤ M := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let C : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hDopen : IsOpen D := by
    simpa only [D] using PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  have hCopen : IsOpen C := by
    simpa only [C, PParabolic.spaceTimeCylinder] using hDopen.prod isOpen_Ioo
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) R) b T =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) := by
    change (volume.restrict (PParabolic.euclideanBall (n := n) R)).prod
        (volume.restrict (Ioo b T)) =
      volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨F, hF, hfbound⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top hf
  have hfmeas : AEStronglyMeasurable f (volume.restrict C) := by
    simpa only [C, hmeasure] using hf.aestronglyMeasurable
  have hfbound' : ∀ᵐ z ∂volume.restrict C, |f z| ≤ F := by
    simpa only [C, hmeasure, Real.norm_eq_abs] using hfbound
  have hUbound' : ∀ᵐ z ∂volume.restrict C, |U z| ≤ M := by
    simpa only [D, C, hmeasure] using hUbound
  have htests := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_weakIntegrand_and_source_mul_test (n := n) (p := p) hR hbt henergy hf
  have heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule C,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ)
        (volume.restrict C) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict C) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ z
          ∂volume.restrict C) =
        ∫ z, f z * φ.val z ∂volume.restrict C := by
    intro φ
    obtain ⟨hweak, hsource⟩ := htests φ
    have he := hraw φ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [D, C, hmeasure] using hweak
    · simpa only [D, C, hmeasure] using hsource
    · simpa only [D, C, hmeasure] using he
  obtain ⟨v, hvcont, hvU⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_interior_continuous_representative
      hn p hp R b T F M hR hbt hF hM U f G henergy hfmeas hfbound' heq hUbound'
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ C then v ⟨z, hz⟩ else 0
  have hVcont : ContinuousOn V C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : C.domRestrict V = v := by
      funext z
      rcases z with ⟨z, hz⟩
      change (if hz' : z ∈ C then v ⟨z, hz'⟩ else 0) = v ⟨z, hz⟩
      rw [dif_pos hz]
    rw [hdom]
    exact hvcont
  have hVU : V =ᵐ[volume.restrict C] U := by
    filter_upwards [hvU, ae_restrict_mem hCopen.measurableSet] with z hval hz
    simp only [V, dif_pos hz]
    exact hval hz
  have hclosed : ∀ᵐ z ∂volume.restrict C, -M ≤ U z ∧ U z ≤ M := by
    filter_upwards [hUbound'] with z hz
    exact abs_le.mp hz
  have hpoint := PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1 C U V (-M) M hCopen hVcont hVU hclosed
  refine ⟨V, hVcont, hVU, ?_⟩
  intro z hz
  exact abs_le.mpr (hpoint z hz)

end PParabolic.Regularity.Internal.LocalEnergy.Degenerate
end
