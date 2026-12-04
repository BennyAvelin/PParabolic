/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Subtraction of time-dual elements evaluates as the difference of their evaluations. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDual_difference_evaluation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (G H : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G - H) t (u t) ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G) t (u t) -
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T H) t (u t) ∂PParabolic.FunctionSpaces.timeMeasure T := by
  have hsub : (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G - H) :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G) t -
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T H) t := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
    exact Lp.coeFn_sub G H
  apply integral_congr_ae
  filter_upwards [hsub] with t ht
  exact congrArg (fun K : StrongDual ℝ (PParabolic.MixedGraph p hD) => K (u t)) ht
end Wiener.Resolutivity.Obstacle
end
