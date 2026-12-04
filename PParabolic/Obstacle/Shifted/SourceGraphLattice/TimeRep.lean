/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.SpatialLattice
namespace Wiener
end Wiener


/-! Timewise representatives for lattice operations. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener
theorem _root_.PParabolic.Obstacle.Internal.sourceTimeMinimum_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD (u t) (v t) := by
  have hmin : (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => u t - PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) t := by
    change ((u - PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
      ℝ → PParabolic.MixedGraph p hD) =ᵐ[ PParabolic.FunctionSpaces.timeMeasure T] _
    exact Lp.coeFn_sub _ _
  have hplus := PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT (u - v)
  have hsub : (u - v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => u t - v t := Lp.coeFn_sub _ _
  filter_upwards [hmin, hplus, hsub] with t hmin hplus hsub
  calc
    PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v t =
        u t - PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) t := hmin
    _ = u t - PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD ((u - v) t) :=
      congrArg (fun a => u t - a) hplus
    _ = u t - PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t - v t) :=
      congrArg (fun a => u t - PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD a) hsub
    _ = PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD (u t) (v t) := rfl

theorem _root_.PParabolic.Obstacle.Internal.sourceTimeMaximum_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD (u t) (v t) := by
  have hmax : (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => v t + PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) t := by
    change ((v + PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
      ℝ → PParabolic.MixedGraph p hD) =ᵐ[ PParabolic.FunctionSpaces.timeMeasure T] _
    exact Lp.coeFn_add _ _
  have hplus := PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT (u - v)
  have hsub : (u - v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => u t - v t := Lp.coeFn_sub _ _
  filter_upwards [hmax, hplus, hsub] with t hmax hplus hsub
  calc
    PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v t =
        v t + PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v) t := hmax
    _ = v t + PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD ((u - v) t) :=
      congrArg (fun a => v t + a) hplus
    _ = v t + PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t - v t) :=
      congrArg (fun a => v t + PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD a) hsub
    _ = PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD (u t) (v t) := rfl

theorem _root_.PParabolic.Obstacle.Internal.sourceA5_time_positive_value {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x) 0) := by
  have hplus := PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT u
  filter_upwards [hplus] with t ht
  have htime : PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t =
      PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t) := ht
  have hvalue := (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (u t)).1
  have hclass := Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.snd) htime)
  filter_upwards [hclass, hvalue] with x htime hvalue
  exact htime.trans hvalue

end Wiener
end
