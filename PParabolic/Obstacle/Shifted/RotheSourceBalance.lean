/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Obstacle.Shifted.RotheSourceTimeTransport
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

/-- The balance of the restricted classes is the balance of their source-time lifts. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_balance_of_restrictions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (a b c : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (f g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (ha : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T a = f)
    (hb : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T b = g)
    (hbalance : f+g = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T c) : a+b = c := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_injective q T
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T (a+b) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T a+PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T b :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_add q T a b
    _ = f+g := congrArg₂ (fun x y => x+y) ha hb
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T c := hbalance
end Wiener.Resolutivity.Obstacle
end
