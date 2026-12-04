/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.JointTime
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29Eq_q_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
    ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact Lp.memLp d.q

/-- For every regularized solution and smooth spacetime test, the reaction is
bounded by the coefficient almost everywhere, the three terms are integrable,
and the weak equation holds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_joint_equation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ z.lim.mu y ∧
      z.lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    Integrable (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => (d.q y + z.lim.mu y) * φ.val y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (-(∫ y, z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (d.q y + z.lim.mu y) * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ := hm
  have hφm : MemLp φ.val 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have hrhs : Integrable (fun y => (d.q y + z.lim.mu y) * φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    ((Wiener.Resolutivity.Obstacle.c29Eq_q_memLp d).add (Lp.memLp z.lim.mu)).integrable_mul hφm
  have hflux := PParabolic.Analysis.Internal.integrable_dual_inner p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (z.maps.G z.lim.u))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
  have htest := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_canonical_joint_test_time_identity d z φ
  let v : d.X := Classical.choose htest
  have hs := Classical.choose_spec htest
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z
  have he := hc.2.2.2.2.2.2.1 v
  have hG : (∫ y, inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y)) (z.maps.G v y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hs.2.1] with y hy
    exact congrArg (fun ξ : PParabolic.HilbertVec n => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y)) ξ) hy
  have hP : (∫ y, (d.q y + z.lim.mu y) * z.maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (d.q y + z.lim.mu y) * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hs.1] with y hy
    exact congrArg (fun ξ : ℝ => (d.q y + z.lim.mu y) * ξ) hy
  have hleft := congrArg₂ (fun x y : ℝ => x + y) hs.2.2.2 hG
  exact ⟨hc.2.2.2.2.2.1,hs.2.2.1,hflux,hrhs,hleft.symm.trans (he.trans hP)⟩

end Wiener.Resolutivity.Obstacle
end
