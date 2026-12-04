/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHTimeBoundsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHTimeBoundsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

private theorem eulerHTimePowerFromSquare (p x W : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hbound : x ^ 2 ≤ W) : x ^ p ≤ W ^ (p / 2) := by
  have hpdiv : 0 ≤ p / 2 := div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)
  have h := Real.rpow_le_rpow (sq_nonneg x) hbound hpdiv
  have he : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [he] at h
  exact h

private theorem eulerGenericHTimeBounds {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : PParabolic.Exponent) (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (U : Fin (N+1) → H) (W : ℝ) (hW : ∀ j, ‖U j‖ ^ 2 ≤ W) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN (fun k => U k.succ) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ T * W ^ (p.val / 2) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hT hN U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ T * W ^ (p.val / 2) := by
  have hpow (j : Fin (N+1)) : ‖U j‖ ^ p.val ≤ W ^ (p.val / 2) :=
    eulerHTimePowerFromSquare p.val _ W p.pos.le (norm_nonneg _) (hW j)
  have hstep : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep (0 : ℝ) T N :=
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN).le
  have hsum : (∑ k : Fin N, ‖U k.succ‖ ^ p.val) ≤ N * W ^ (p.val / 2) := by
    calc
      _ ≤ ∑ _k : Fin N, W ^ (p.val / 2) := Finset.sum_le_sum (fun k _ => hpow k.succ)
      _ = _ := by simp
  have hadj : (∑ k : Fin N, (‖U k.castSucc‖ ^ p.val + ‖U k.succ‖ ^ p.val)) ≤
      N * (2 * W ^ (p.val / 2)) := by
    calc
      _ ≤ ∑ _k : Fin N, (2 * W ^ (p.val / 2)) :=
        Finset.sum_le_sum (fun k _ => by linarith [hpow k.castSucc, hpow k.succ])
      _ = _ := by simp
  have hNtau : (N : ℝ) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N = T := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep]
    field_simp
    ring
  constructor
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    calc
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N * (N * W ^ (p.val / 2)) :=
        mul_le_mul_of_nonneg_left hsum hstep
      _ = ((N : ℝ) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N) * W ^ (p.val / 2) := by ring
      _ = T * W ^ (p.val / 2) := by rw [hNtau]
  · calc
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N / 2 *
          ∑ k : Fin N, (‖U k.castSucc‖ ^ p.val + ‖U k.succ‖ ^ p.val) :=
        PParabolic.Existence.Internal.Evolution.integral_rpow_affineProfile_le_adjacent_sharp p hT hN U
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N / 2 * (N * (2 * W ^ (p.val / 2))) :=
        mul_le_mul_of_nonneg_left hadj (div_nonneg hstep (by norm_num))
      _ = ((N : ℝ) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N) * W ^ (p.val / 2) := by ring
      _ = T * W ^ (p.val / 2) := by rw [hNtau]
private theorem eulerHTimeBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceHTimeBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ)
    (hW : ∀ j : Fin (N+1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤ W) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          d.T * W ^ (p.val / 2) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T * W ^ (p.val / 2) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let U : Fin (N+1) → d.H := fun k => j (u k)
  have hg := Wiener.Resolutivity.Obstacle.eulerGenericHTimeBounds p d.T d.T_pos N hN U W hW
  constructor
  · have heq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => U k.succ) t‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [Wiener.Resolutivity.Obstacle.eulerHTimeBar_eq_step d N hN u t]
      rfl
    exact heq.le.trans hg.1
  · have heq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      apply integral_congr_ae
      filter_upwards [] with t
      have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t
      have hm := PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      exact congrArg (fun z : d.H => ‖z‖ ^ p.val) (h.trans hm)
    exact heq.le.trans hg.2

end Wiener.Resolutivity.Obstacle
end
