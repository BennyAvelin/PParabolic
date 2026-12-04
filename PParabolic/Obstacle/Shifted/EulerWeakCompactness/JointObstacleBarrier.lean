/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Joint
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.LocallyConvex.Separation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c11Joint_ae_property_cylinder_to_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {Q : PParabolic.Space n × ℝ → Prop}
    (h : ∀ᵐ y ∂volume.restrict d.Q, Q y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, Q y := by
  change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), Q y
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact h

/-- Barrier estimate using the joint product value and gradient maps. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_step3_barrier_joint
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k) (uk : ℕ → d.X)
    (hC9Step1 : ∀ k, ∃ v : d.X, ∃ V : ℝ → d.H,
      ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
      (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              if P v y > 0 then
                inner ℝ
                  (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y))
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y)
              else 0 ∂volume =
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)) :
    ∀ k, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P (uk k) y ≥ d.psiExtension y - epsilon k := by
  intro k
  have hBarrierQ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_capped_penalty_step2_joint d (epsilon k) (hepsilon k)
    P hP G hG (uk k) (hC9Step1 k)).1
  exact Wiener.Resolutivity.Obstacle.c11Joint_ae_property_cylinder_to_product d hBarrierQ

/-- The product-a.e. barrier output is equivalent to the cylinder-a.e.
form used by the joint penalty estimates theorem. -/
private theorem c11_step3_barrier_joint_output_ae_iff
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {Q : PParabolic.Space n × ℝ → Prop} :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, Q y) ↔
      (∀ᵐ y ∂volume.restrict d.Q, Q y) := by
  constructor
  · intro h
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), Q y at h
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] at h
    exact h
  · intro h
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), Q y
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact h

end Wiener.Resolutivity.Obstacle

end
