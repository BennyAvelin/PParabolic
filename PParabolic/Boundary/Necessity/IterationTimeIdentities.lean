/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IterationGeometryShift
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Necessity

@[expose] noncomputable def _root_.PParabolic.Boundary.Necessity.iterationTime (j : ℤ) : ℝ := -2 * PParabolic.Capacity.Necessity.dyadicTime j

@[expose] noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.iterationInterval (j : ℤ) : Set ℝ :=
  Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (PParabolic.Boundary.Necessity.iterationTime j)

theorem _root_.PParabolic.Boundary.Internal.Necessity.iteration_time_identities (j : ℤ) :
    PParabolic.Boundary.Necessity.iterationTime (j-1) = -4 * PParabolic.Capacity.Necessity.dyadicTime j ∧
    PParabolic.Boundary.Necessity.iterationTime j = -2 * PParabolic.Capacity.Necessity.dyadicTime j ∧
    (volume (PParabolic.Boundary.Internal.Necessity.iterationInterval j)).toReal = 2 * PParabolic.Capacity.Necessity.dyadicTime j ∧
    2 * PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Capacity.Necessity.dyadicTime (j-1) := by
  have h := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor j
  have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  dsimp [PParabolic.Boundary.Necessity.iterationTime, PParabolic.Boundary.Internal.Necessity.iterationInterval]
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ -2 * PParabolic.Capacity.Necessity.dyadicTime j - -2 * PParabolic.Capacity.Necessity.dyadicTime (j-1))]
  exact ⟨by linarith, rfl, by linarith, h⟩

end Wiener.Necessity
