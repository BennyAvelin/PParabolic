/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c9_continuousOn_cylinder_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ContinuousOn f (closure d.Q)) : MemLp f p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hsmQ : AEStronglyMeasurable f (volume.restrict d.Q) :=
    (hf.mono subset_closure).aestronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hsm : AEStronglyMeasurable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change AEStronglyMeasurable f ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hsmQ
  obtain ⟨C, hC⟩ := ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_closure_compact d).image_of_continuousOn hf).isBounded.exists_norm_le
  refine MemLp.of_bound hsm C ?_
  have hq : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hq] with y hy
  exact hC (f y) ⟨y, subset_closure hy, rfl⟩

/-- The two source fluxes pair integrably with a joint Lp gradient on each initial cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_fluxes_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z w : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (t : ℝ) (ht : t ≤ d.T) :
    Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (w y)) (volume.restrict (d.D ×ˢ Ioo 0 t)) ∧
    Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z y)) (w y))
      (volume.restrict (d.D ×ˢ Ioo 0 t)) := by
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have ha : MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Obstacle.c9_continuousOn_cylinder_memLp d d.aExtension
      (d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder)
  have hg : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Obstacle.c9_continuousOn_cylinder_memLp d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient_contDiff_one d).continuous.continuousOn
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hr
    exact hr
  have hψ := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd
    d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) ha hg 0 1).1
  have hz := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd
    d.aExtension z ha (Lp.memLp z) 0 1).1
  have hsub : d.D ×ˢ Ioo 0 t ⊆ d.Q := by
    intro y hy
    exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 ht⟩⟩
  have hmeasure : volume.restrict (d.D ×ˢ Ioo 0 t) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict (d.D ×ˢ Ioo 0 t) ≤
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono_set volume hsub
  exact ⟨(PParabolic.Analysis.Internal.integrable_dual_inner p hψ (Lp.memLp w)).mono_measure hmeasure,
    (PParabolic.Analysis.Internal.integrable_dual_inner p hz (Lp.memLp w)).mono_measure hmeasure⟩

end Wiener.Resolutivity.Obstacle
end
