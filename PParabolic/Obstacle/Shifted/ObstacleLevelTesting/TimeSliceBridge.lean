/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- A localized source-time integrand agrees with its time-slice integral. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_time_slice {T : ℝ} (hT : 0 < T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (F W : ℝ → ℝ)
    (hW : W =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] (Ioo (0 : ℝ) t.val).indicator F) :
    (∫ s, W s ∂volume.restrict (Ioo (0 : ℝ) T)) =
      ∫ s, F s.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  rw [integral_congr_ae hW, integral_indicator measurableSet_Ioo]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ t.property.1 F]
  change (∫ x in Ioo (0 : ℝ) t.val, F x ∂volume.restrict (Ioo (0 : ℝ) T)) = ∫ x in (0 : ℝ)..t.val, F x
  rw [intervalIntegral.integral_of_le t.property.1]
  have hs : Ioo (0 : ℝ) t.val ⊆ Ioo (0 : ℝ) T := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le hx.2 t.property.2⟩
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hs]
  apply setIntegral_congr_set
  exact Ioo_ae_eq_Ioc
end Wiener.Resolutivity.Obstacle
end
