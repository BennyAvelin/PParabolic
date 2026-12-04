/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.SpatialLattice
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimeRep
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositiveGradient

/-! Time-Bochner lattice operations and their source representatives. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener
private theorem sourceA5_time_min_value {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => min ((u t).val.snd x) ((v t).val.snd x)) := by
  have hmin := PParabolic.Obstacle.Internal.sourceTimeMinimum_characterization hn p hD T hT u v
  filter_upwards [hmin] with t ht
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMinimum_characterization hn p hD (u t) (v t)).1
  have htime : PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v t =
      PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD (u t) (v t) := ht
  exact (Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.snd) htime)).trans hlat

private theorem sourceA5_time_min_gradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | (u t).val.snd y ≤ (v t).val.snd y}
          (fun y => (u t).val.fst.val.snd y) x +
          Set.indicator {y | (u t).val.snd y > (v t).val.snd y}
          (fun y => (v t).val.fst.val.snd y) x) := by
  have hmin := PParabolic.Obstacle.Internal.sourceTimeMinimum_characterization hn p hD T hT u v
  filter_upwards [hmin] with t ht
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMinimum_characterization hn p hD (u t) (v t)).2
  have htime : PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v t =
      PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD (u t) (v t) := ht
  exact (Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.fst.val.snd) htime)).trans hlat

private theorem sourceA5_time_max_value {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x) ((v t).val.snd x)) := by
  have hmax := PParabolic.Obstacle.Internal.sourceTimeMaximum_characterization hn p hD T hT u v
  filter_upwards [hmax] with t ht
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMaximum_characterization hn p hD (u t) (v t)).1
  have htime : PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v t =
      PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD (u t) (v t) := ht
  exact (Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.snd) htime)).trans hlat

private theorem sourceA5_time_max_gradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | (u t).val.snd y > (v t).val.snd y}
          (fun y => (u t).val.fst.val.snd y) x +
          Set.indicator {y | (u t).val.snd y ≤ (v t).val.snd y}
          (fun y => (v t).val.fst.val.snd y) x) := by
  have hmax := PParabolic.Obstacle.Internal.sourceTimeMaximum_characterization hn p hD T hT u v
  filter_upwards [hmax] with t ht
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMaximum_characterization hn p hD (u t) (v t)).2
  have htime : PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v t =
      PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD (u t) (v t) := ht
  exact (Lp.ext_iff.mp
    (congrArg (fun q : PParabolic.MixedGraph p hD => q.val.fst.val.snd) htime)).trans hlat

private theorem sourceA5_time_equal_gradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (_hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (u t).val.snd x = (v t).val.snd x →
        (u t).val.fst.val.snd x = (v t).val.fst.val.snd x := by
  filter_upwards [] with t
  exact (PParabolic.Obstacle.Internal.source_A5_spatial_lattice hn p hD (u t) (v t)).2.2.2.2

/-- The timewise positive part, minimum, and maximum are source Bochner classes;
their spatial values and gradients, including equality-set agreement, hold for
almost every time and almost every spatial point. -/
private theorem source_A5_time_lattice {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ uPlus uMin uMax : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      uPlus = PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u ∧
      uMin = PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v ∧
      uMax = PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uPlus t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((u t).val.snd x) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uPlus t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Set.indicator {y | (u t).val.snd y > 0}
            (fun y => (u t).val.fst.val.snd y) x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uMin t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => min ((u t).val.snd x) ((v t).val.snd x))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uMin t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Set.indicator {y | (u t).val.snd y ≤ (v t).val.snd y}
            (fun y => (u t).val.fst.val.snd y) x +
            Set.indicator {y | (u t).val.snd y > (v t).val.snd y}
            (fun y => (v t).val.fst.val.snd y) x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uMax t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((u t).val.snd x) ((v t).val.snd x))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (uMax t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Set.indicator {y | (u t).val.snd y > (v t).val.snd y}
            (fun y => (u t).val.fst.val.snd y) x +
            Set.indicator {y | (u t).val.snd y ≤ (v t).val.snd y}
            (fun y => (v t).val.fst.val.snd y) x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (u t).val.snd x = (v t).val.snd x →
          (u t).val.fst.val.snd x = (v t).val.fst.val.snd x) := by
  refine ⟨PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u,
    PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v,
    PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v, rfl, rfl, rfl,
    PParabolic.Obstacle.Internal.sourceA5_time_positive_value hn p hD T hT u,
    PParabolic.Obstacle.Internal.sourceA5_time_positive_gradient hn p hD T hT u,
    sourceA5_time_min_value hn p hD T hT u v,
    sourceA5_time_min_gradient hn p hD T hT u v,
    sourceA5_time_max_value hn p hD T hT u v,
    sourceA5_time_max_gradient hn p hD T hT u v,
    sourceA5_time_equal_gradient hn p hD T hT u v⟩

end Wiener
end
