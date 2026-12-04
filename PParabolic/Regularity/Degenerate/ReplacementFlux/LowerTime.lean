/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.Necessity
open Evolution

/-- The literal positive lower-time sequence, strictly inside the source slab. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Necessity.lowerEnergyTime {b T : ℝ} (hbt : b < T) (j : ℕ) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨b+(T-b)/((j:ℝ)+2),by
    have hj : 1 ≤ (j:ℝ)+2 := by have h := Nat.cast_nonneg (α := ℝ) j; linarith
    have hpos : 0 < (T-b)/((j:ℝ)+2) := div_pos (sub_pos.mpr hbt) (by positivity)
    constructor
    · linarith
    · have hle := div_le_self (sub_nonneg.mpr hbt.le) hj
      linarith⟩

theorem _root_.PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_pos {b T : ℝ} (hbt : b < T) (j : ℕ) :
    b < (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val := by
  change b < b+(T-b)/((j:ℝ)+2)
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hbt) (by positivity))

theorem _root_.PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_tendsto {b T : ℝ} (hbt : b < T) :
    Tendsto (fun j => (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val) atTop (𝓝 b) := by
  have H := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (T-b)).comp (tendsto_add_atTop_nat 2)
  have he : Tendsto (fun j : ℕ => (T-b)/((j:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using H
  change Tendsto (fun j : ℕ => b+(T-b)/((j:ℝ)+2)) atTop (𝓝 b)
  simpa only [add_zero] using he.const_add b

/-- Genuine dominated convergence of the literal source time-slice integrals
as their positive lower endpoints approach the original initial time. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.tendsto_integral_lower_timeSlice {b T : ℝ} (hbt : b < T)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun j => ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))
      atTop (𝓝 (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  let F : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)).indicator f
  have hm (j) : AEStronglyMeasurable (F j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hf.aestronglyMeasurable.indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
  have hb (j) : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖F j τ‖ ≤ ‖f τ‖ := by
    filter_upwards [] with τ
    by_cases ht : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
    · simp only [F,Set.indicator_of_mem ht,le_refl]
    · simp only [F,Set.indicator_of_notMem ht,norm_zero,norm_nonneg]
  have hc : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Tendsto (fun j => F j τ) atTop (𝓝 (f τ)) := by
    filter_upwards [] with τ
    have he : ∀ᶠ j in atTop, (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val < τ.val :=
      (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_tendsto hbt).eventually (eventually_lt_nhds τ.property.1)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    exact (Set.indicator_of_mem (show τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) from
      ⟨hj,τ.property.2.le⟩) f).symm
  have H := tendsto_integral_of_dominated_convergence (fun τ => ‖f τ‖) hm hf.norm hb hc
  have heq (j) : (∫ τ, F j τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) :=
    integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
  simpa only [heq] using H
end Wiener.Necessity
