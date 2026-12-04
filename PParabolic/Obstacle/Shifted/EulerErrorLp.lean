/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerEnergyCore
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerErrorLp
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
import PParabolic.Obstacle.Shifted.EulerTimeTransport
import PParabolic.Analysis.LpSections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerErrorGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerErrorGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

private theorem bar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk

/-- The actual affine-minus-step error has a source-time L2 representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerError_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) 2 (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp
    (↑d : PParabolic.RotheData n p) N hN u
  change MemLp (fun t =>
    (show d.H from PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt
      (↑d : PParabolic.RotheData n p) N hN u t) -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt
        (↑d : PParabolic.RotheData n p) N hN u t))
      2 (PParabolic.FunctionSpaces.timeMeasure d.T) at h
  rw [← PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_eq_eulerHatPathExt,
    ← PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt_eq_eulerBarPathExt] at h
  exact h

/-- The source L2 error norm is exactly the discrete interpolation error. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerError_norm_sq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    let f := fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)
    ‖(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerError_memLp d N hN u).toLp f‖ ^ 2 =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * ∑ k : Fin N,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ - u k.castSucc)‖ ^ 2 := by
  let dE : PParabolic.RotheData n p := ↑d
  change ‖(PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp dE N hN u).toLp
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt dE N hN u t -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := dE.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen dE.center dE.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt dE N hN u t))‖ ^ 2 =
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau dE N hN / 3 * ∑ k : Fin N,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := dE.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen dE.center dE.radius)
        (u k.succ - u k.castSucc)‖ ^ 2
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerError_norm_sq dE N hN u

end Wiener.Resolutivity.Obstacle
end
