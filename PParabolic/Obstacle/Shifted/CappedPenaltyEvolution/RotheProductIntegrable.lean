/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open scoped ENNReal
private theorem c7Product_background_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle

private theorem c7Product_penalty_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d)
    d.psiExtension_smooth.continuous.aestronglyMeasurable V
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) d.psiExtension V =
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) := by
    funext y
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    rfl
  rw [heq] at h
  exact h


/-- The source flux and penalty pair integrably with an arbitrary product test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7Rothe_productIntegrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon)
    (V W : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G H : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (H y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * W y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have hrange := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hrange
    exact hrange
  have hflux : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y))
      p.dual.q μ :=
    (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd d.aExtension G
      (Wiener.Resolutivity.Obstacle.c7Product_background_memLp d) (Lp.memLp G) 0 1).1
  have hpen : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      ∞ μ := Wiener.Resolutivity.Obstacle.c7Product_penalty_memLp d epsilon he V
  have hpair := PParabolic.Analysis.Internal.integrable_dual_inner p hflux (Lp.memLp H)
  have hpendual : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      p.dual.q μ := hpen.mono_exponent le_top
  have hpenpair := hpendual.integrable_mul (Lp.memLp W)
  exact hpair.add hpenpair
end Wiener.Resolutivity.Obstacle
end
