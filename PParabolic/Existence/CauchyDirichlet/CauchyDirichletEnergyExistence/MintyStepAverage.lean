/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import Mathlib.Tactic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Pairing positivity for time-cell step profiles. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- Cellwise nonnegative dual actions give a nonnegative time pairing. -/
private theorem dd12_step_pairing_nonnegative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (A : Fin K → StrongDual ℝ V) (v : Fin K → V)
    (h : ∀ k, 0 ≤ A k (v k)) :
    0 ≤ ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK A t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  apply integral_nonneg
  intro t
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  exact h _

/-- Pointwise monotonicity persists under the source cell averages. -/
private theorem dd12_average_pairing_nonnegative {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (f g : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : V) (h : ∀ t, 0 ≤ (f t - g t) v) (k : Fin K) :
    0 ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK f k -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g k) v := by
  have ha := PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniformTimeAverage_dual_action_lower a b hab hK
    (fun t => f t - g t) (hf.sub hg) v 0 h k
  have hμ : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ) ≤
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (fun t => f t - g t) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK f k -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g k := by
    change (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • ∫ t, (f t - g t) ∂_ = _
    rw [integral_sub (hf.mono_measure hμ) (hg.mono_measure hμ), smul_sub]
    rfl
  rw [hs] at ha
  exact ha

/-- Averaged cellwise monotonicity yields the full step-profile pairing. -/
private theorem dd12_averaged_step_pairing_nonnegative {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (f g : Fin K → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hf : ∀ k, Integrable (f k) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hg : ∀ k, Integrable (g k) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : Fin K → V) (h : ∀ k t, 0 ≤ (f k t - g k t) (v k)) :
    0 ≤ ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (f k) k -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (g k) k) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  apply dd12_step_pairing_nonnegative
  intro k
  exact dd12_average_pairing_nonnegative a b hab hK (f k) (g k) (hf k) (hg k)
    (v k) (h k) k

/-- The literal difference of the averaged flux profiles has nonnegative pairing. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_averaged_difference_pairing_nonnegative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : ℝ) (hab : a < b)
    {K : ℕ} (hK : 0 < K)
    (f g : Fin K → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hf : ∀ k, Integrable (f k) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hg : ∀ k, Integrable (g k) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u v : Fin K → V) (h : ∀ k t, 0 ≤ (f k t - g k t) (u k - v k)) :
    0 ≤ ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (f k) k) t -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (g k) k) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK u t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  apply integral_nonneg
  intro t
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  exact Wiener.Resolutivity.Dirichlet.dd12_average_pairing_nonnegative a b hab hK _ _ (hf _) (hg _) _ (h _) _

end Wiener.Resolutivity.Dirichlet
end
