/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Measurability of the cutoffs in the second time splice. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The source time cutoff has the expected representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_timeCut_coe {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun r : ℝ => (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioo s.val t.val).indicator (fun r : ℝ => u.1 r) := by
  let _ : NullSingletonClass (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hs := Ioo_ae_eq_Ioc (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (a := s.val) (b := t.val)
  filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t, hs] with r hr he
  have hi : r ∈ Set.Ioo s.val t.val ↔ r ∈ Set.Ioc s.val t.val := Iff.of_eq he
  by_cases hm : r ∈ Set.Ioo s.val t.val
  · exact hr.trans ((Set.indicator_of_mem (hi.mp hm) _).trans (Set.indicator_of_mem hm _).symm)
  · have hm' : r ∉ Set.Ioc s.val t.val := fun h => hm (hi.mpr h)
    exact hr.trans ((Set.indicator_of_notMem hm' _).trans (Set.indicator_of_notMem hm _).symm)

/-- Both time cutoffs in the after-splice are measurable and have measurable
source representatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_cutoffs_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    MeasurableSet (Set.Ioo (0 : ℝ) t.val) ∧
    MeasurableSet (Set.Ioo t.val d.T) ∧
    AEStronglyMeasurable
      ((Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w1.1 r))
      (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    AEStronglyMeasurable
      ((Set.Ioo t.val d.T).indicator (fun r : ℝ => w2.1 r))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  refine ⟨measurableSet_Ioo, measurableSet_Ioo, ?_, ?_⟩
  · change AEStronglyMeasurable
      ((Set.Ioo ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)).val t.val).indicator (fun r : ℝ => w1.1 r))
      (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21RestrictedMemLp n p d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t).aestronglyMeasurable
  · change AEStronglyMeasurable
      ((Set.Ioo t.val ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)).val).indicator (fun r : ℝ => w2.1 r))
      (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21RestrictedMemLp n p d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))).aestronglyMeasurable

end Wiener.Resolutivity.Obstacle
end
