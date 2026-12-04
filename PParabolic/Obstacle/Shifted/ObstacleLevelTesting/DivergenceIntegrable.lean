/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Analysis.LpDuality.ConjugateIntegrability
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
/-- The source flux divergence pairs integrably with every product-space test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_divergence_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (t : ℝ) (ht : t ≤ d.T) :
    Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * z y)
      (volume.restrict (d.D ×ˢ Ioo 0 t)) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hc := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure d
  have hsmQ : AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) (volume.restrict d.Q) :=
    (hc.mono subset_closure).aestronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hsm : AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) μ := by
    change AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d)
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hsmQ
  obtain ⟨C,hC⟩ := ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_closure_compact d).image_of_continuousOn hc).isBounded.exists_norm_le
  have hbound : ∀ᵐ y ∂μ, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y‖ ≤ C := by
    have hq : ∀ᵐ y ∂μ, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
    filter_upwards [hq] with y hy
    exact hC _ ⟨y,subset_closure hy,rfl⟩
  have hmem : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) p.dual.q μ := MemLp.of_bound hsm C hbound
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hint := hmem.integrable_mul (Lp.memLp z)
  have hsub : d.D ×ˢ Ioo 0 t ⊆ d.Q := by
    intro y hy
    exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 ht⟩⟩
  have hmeasure : volume.restrict (d.D ×ˢ Ioo 0 t) ≤ μ := by
    change volume.restrict (d.D ×ˢ Ioo 0 t) ≤
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono_set volume hsub
  exact hint.mono_measure hmeasure
end Wiener.Resolutivity.Obstacle
end
