/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
import PParabolic.Existence.Rothe.EulerEnergyPathEstimates
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Time-power and uniform-step estimates for the abstract Euler path. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHTimeBoundsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHTimeBoundsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- A square bound implies the corresponding nonnegative power bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHTimePowerFromSquare (p x W : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hbound : x ^ 2 ≤ W) : x ^ p ≤ W ^ (p / 2) := by
  have hpdiv : 0 ≤ p / 2 := div_nonneg hp (by norm_num : (0 : ℝ) ≤ 2)
  have h := Real.rpow_le_rpow (sq_nonneg x) hbound hpdiv
  have he : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [he] at h
  exact h

/-- Uniform step and affine interpolants inherit a time-integral bound from
uniform square bounds on the knots. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGenericHTimeBounds {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : PParabolic.Exponent) (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (U : Fin (N+1) → H) (W : ℝ) (hW : ∀ j, ‖U j‖ ^ 2 ≤ W) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN (fun k => U k.succ) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ T * W ^ (p.val / 2) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hT hN U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ T * W ^ (p.val / 2) := by
  have hpow (j : Fin (N+1)) : ‖U j‖ ^ p.val ≤ W ^ (p.val / 2) :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerHTimePowerFromSquare p.val _ W p.pos.le (norm_nonneg _) (hW j)
  have hstep : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep (0 : ℝ) T N :=
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN).le
  have hsum : (∑ k : Fin N, ‖U k.succ‖ ^ p.val) ≤ N * W ^ (p.val / 2) := by
    calc
      _ ≤ ∑ _k : Fin N, W ^ (p.val / 2) := Finset.sum_le_sum (fun k _ => hpow k.succ)
      _ = _ := by simp
  have hadj : (∑ k : Fin N,
      (‖U k.castSucc‖ ^ p.val + ‖U k.succ‖ ^ p.val)) ≤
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
      _ = ((N : ℝ) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N) *
          W ^ (p.val / 2) := by ring
      _ = T * W ^ (p.val / 2) := by rw [hNtau]

/-- The abstract Euler bar path agrees with the uniform step profile. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHTimeBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step d N hN u t

/-- The time-integral bounds for the graph inclusions of the piecewise constant
and affine Euler paths follow from a uniform square bound at the knots. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHTimeBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ)
    (hW : ∀ j : Fin (N+1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤ W) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          d.T * W ^ (p.val / 2) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T * W ^ (p.val / 2) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let U : Fin (N+1) → d.H := fun k => j (u k)
  have hg := PParabolic.Existence.Internal.Existence.Rothe.eulerGenericHTimeBounds p d.T d.T_pos N hN U W hW
  constructor
  · have heq :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
            (fun k => U k.succ) t‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHTimeBar_eq_step d N hN u t]
      rfl
    exact heq.le.trans hg.1
  · have heq :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN U
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      apply integral_congr_ae
      filter_upwards [] with t
      have h := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t
      have hm := PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      exact congrArg (fun z : d.H => ‖z‖ ^ p.val) (h.trans hm)
    exact heq.le.trans hg.2

end Wiener.Existence.Rothe
end
