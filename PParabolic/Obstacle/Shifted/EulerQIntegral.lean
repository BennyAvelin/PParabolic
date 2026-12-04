/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerDualBudget
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Existence.Rothe.EulerQIntegral
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.qIntegralGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.qIntegralGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.qIntegralDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

private theorem time_integral_norm {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (p : PParabolic.Exponent) (G : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ‖(G : ℝ → E) t.val‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = ‖G‖ ^ p.val := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun x : ℝ => ‖(G : ℝ → E) x‖ ^ p.val)]
  exact (PParabolic.Analysis.Internal.lp_norm_rpow_integral p G).symm

private theorem cDataEulerQ_point {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t = ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : ℝ → StrongDual ℝ d.V) t‖ := by
  rfl
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerQ_integral_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ^ p.conjugate := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_identity
    (↑d : PParabolic.RotheData n p)
  have hi : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm
          (↑d : PParabolic.RotheData n p) t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t =>
      congrArg (fun x : ℝ => x ^ p.conjugate) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm_toEvolutionData d t.val)
  have hn := congrArg (fun f : d.XStar => ‖f‖ ^ p.conjugate)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)
  exact hi.trans (h.trans hn.symm)

end Wiener.Resolutivity.Obstacle
end
