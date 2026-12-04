/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
namespace Wiener
end Wiener


/-! Timewise positive-part gradient representative. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener
theorem _root_.PParabolic.Obstacle.Internal.sourceA5_time_positive_gradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | (u t).val.snd y > 0}
          (fun y => (u t).val.fst.val.snd y) x) := by
  have hplus := PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT u
  filter_upwards [hplus] with t ht
  have htime : PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t =
      PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t) := ht
  have hspec := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (u t)
  have hclass := Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.fst.val.snd) htime)
  filter_upwards [hclass, hspec.2.2.1, (u t).property] with x htime hgrad hvalue
  calc
    (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t).val.fst.val.snd x =
        (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)).val.fst.val.snd x := htime
    _ = PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
        ((u t).val.fst.val.fst : PParabolic.Space n → ℝ)
        ((u t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := hgrad
    _ = Set.indicator {y | (u t).val.snd y > 0}
        (fun y => (u t).val.fst.val.snd y) x := by
      change (if 0 < (u t).val.fst.val.fst x then
        (u t).val.fst.val.snd x else 0) = _
      by_cases hx : 0 < (u t).val.snd x
      · have hx' : 0 < (u t).val.fst.val.fst x := by
          simpa only [hvalue] using hx
        simp [hx, hx', Set.indicator]
      · have hx' : ¬ 0 < (u t).val.fst.val.fst x := by
          simpa only [hvalue] using hx
        simp [hx, hx', Set.indicator]

end Wiener
end
