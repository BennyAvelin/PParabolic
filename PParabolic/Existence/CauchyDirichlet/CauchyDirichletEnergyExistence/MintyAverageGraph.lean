/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Averaging the source operator on graph-valued step paths. -/
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyAverageGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyAverageDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := PParabolic.MixedGraph p hD) (F := ℝ) (𝕜' := ℝ)
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_average_operator_step {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK w t)) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k)) k) := by
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile (PParabolic.MixedGraph p hD)
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyAverageDualSpace p hD) inferInstance a b hab K hK w
    (fun t z => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t z)
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_average_operator_average {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    {K : ℕ} (hK : 0 < K) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK v t)) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK v k)) k) := by
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_average_operator_step hn p hD hDb hab F hK
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK v)

end Wiener.Resolutivity.Dirichlet
end
