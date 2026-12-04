/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The solution contact term and time barrier give the two source bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pointwise_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (w : d.X) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P w y)
    (hmu : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hcontact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P w y - d.psiExtension y) = 0)
    (hbarrier : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P w y ∧ P w y ≤ 0 ∧ -y.2 * ‖d.q‖ ≤ P w y) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * P w y ≤ 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2) := by
  have hq0 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y ≤ 0 := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), d.q y ≤ 0
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact d.q_nonpos
  have hqbound : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.q y‖ ≤ ‖d.q‖ := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      ‖d.q y‖ ≤ ‖d.q‖
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d
  have hpsi0 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ 0 := by
    have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
    filter_upwards [hself] with y hy
    exact d.psi_nonpos y hy
  have hreaction : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * P w y ≤ 0 := by
    filter_upwards [hcontact, hmu, hObstacle, hpsi0] with y hc hm hob hpsi
    have heq : mu y * P w y = mu y * d.psiExtension y := by
      nlinarith [hc, hm.1, hob]
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hm.1 hpsi
  have hforce : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2 := by
    filter_upwards [hq0, hqbound, hbarrier] with y hq hqn hb
    have hM : 0 ≤ ‖d.q‖ := norm_nonneg _
    have hminusq : 0 ≤ -d.q y := by linarith [hq]
    have hqle : -d.q y ≤ ‖d.q‖ := by
      have habs := abs_le.mp (show |d.q y| ≤ ‖d.q‖ by
        simpa [Real.norm_eq_abs] using hqn)
      linarith [habs.1]
    have hwzero : 0 ≤ -P w y := by linarith [hb.2.1]
    have hwbound : -P w y ≤ y.2 * ‖d.q‖ := by linarith [hb.2.2]
    have hleft : d.q y * P w y = (-d.q y) * (-P w y) := by ring
    rw [hleft]
    calc
      (-d.q y) * (-P w y) ≤ ‖d.q‖ * (y.2 * ‖d.q‖) :=
        mul_le_mul hqle hwbound hwzero hM
      _ = y.2 * ‖d.q‖ ^ 2 := by ring
  exact ⟨hreaction, hforce⟩

end Wiener.Resolutivity.Obstacle
end
