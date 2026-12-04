/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Obstacle.Shifted.RotheSourceBalance
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeTools
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Wiener.Evolution
open scoped ENNReal
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphNorm PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualNorm PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactQ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactDualQ

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_q_restriction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_equation_after_identification {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (a b c : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (f g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (F : X → Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (u : X)
    (ha : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T a = f)
    (hb : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T b = g)
    (hbalance : f+g = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T c)
    (hid : b = F u) : a+F u = c := by
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_balance_of_restrictions q T a b c f g ha hb hbalance
  exact (congrArg (fun z => a+z) hid.symm).trans hs
end Wiener.Resolutivity.Obstacle
end
