/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Initial time restriction of the product source cylinder measure. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_initial_cylinder_measure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) (ht : t ≤ d.T) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict {y : PParabolic.Space n × ℝ | y.2 ∈ Ioo 0 t} =
      volume.restrict (d.D ×ˢ Ioo 0 t) := by
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Ioo 0 t}
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioo
  have hset : d.Q ∩ S = d.D ×ˢ Ioo 0 t := by
    ext y
    change (y.1 ∈ d.D ∧ y.2 ∈ Ioo 0 d.T) ∧ y.2 ∈ Ioo 0 t ↔
      y.1 ∈ d.D ∧ y.2 ∈ Ioo 0 t
    constructor
    · intro h
      exact ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1, ⟨h.2.1, lt_of_lt_of_le h.2.2 ht⟩⟩, h.2⟩
  change ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)).restrict S = _
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d, Measure.restrict_restrict hS, Set.inter_comm S d.Q, hset]
end Wiener.Resolutivity.Obstacle
end
