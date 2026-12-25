/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle

private theorem cData_linf_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ (∞ : ℝ≥0∞) μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have htop : eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ ≠ (∞ : ℝ≥0∞) :=
    (Lp.memLp g).eLpNorm_ne_top
  have heq : eLpNormEssSup (g : α → ℝ) μ = ENNReal.ofReal ‖g‖ := by
    calc
      eLpNormEssSup (g : α → ℝ) μ = eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ :=
        (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm
      _ = ENNReal.ofReal ((eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ).toReal) :=
        (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal ‖g‖ := by rw [Lp.norm_def]
  filter_upwards [enorm_ae_le_eLpNormEssSup (g : α → ℝ) μ] with x hx
  have h : ENNReal.ofReal ‖g x‖ ≤ ENNReal.ofReal ‖g‖ := by
    simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, heq] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

/-- Pointwise bounds follow from the source L∞ controls on q and h. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceControlBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (A H Q : ℝ) (ha : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A)
    (hH : ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ H)
    (hQ : ‖d.q‖ ≤ Q) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ Q + H) := by
  let h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d
  have hh : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H := by
    filter_upwards [Wiener.Resolutivity.Obstacle.cData_linf_ae_bound (h.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)), h.coeFn_toLp] with y hy heq
    rw [heq] at hy
    exact hy.trans hH
  have hq : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.q y‖ ≤ Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), ‖d.q y‖ ≤ Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d] with y hy
    exact hy.trans hQ
  refine ⟨ha.and hh, ?_⟩
  filter_upwards [hq, hh] with y hqy hhy
  have h1 : |d.q y| ≤ Q := by simpa only [Real.norm_eq_abs] using hqy
  have h2 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ H := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hhy)
  exact add_le_add h1 h2

end Wiener.Resolutivity.Obstacle
end
