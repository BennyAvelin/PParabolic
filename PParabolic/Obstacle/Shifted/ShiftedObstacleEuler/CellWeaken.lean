/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FluxWitness
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6CellGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6CellGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

/-- Decreasing coercivity and increasing the growth constant preserves the cell estimate. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6CellEnergy_weaken {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N) (cpE CpE : ℝ) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness p)
    (hcp : w.cp ≤ cpE) (hCp : CpE ≤ w.Cp)
    (hcell : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cpE * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, CpE * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, w.Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have hgrad : 0 ≤ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val :=
    Real.rpow_nonneg (norm_nonneg _) _
  have htau : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hleft : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cpE * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcp hgrad) htau
    linarith only [hm]
  have hint : 0 ≤ ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, ‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_nonneg
    intro t
    apply integral_nonneg
    intro x
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hright : (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, CpE * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, w.Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simp_rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right hCp hint
  have hlast : (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, CpE * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, w.Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    linarith only [hright]
  exact (hleft.trans hcell).trans hlast

end Wiener.Resolutivity.Obstacle
end
