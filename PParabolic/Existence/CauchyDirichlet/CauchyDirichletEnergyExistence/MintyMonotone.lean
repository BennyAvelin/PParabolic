/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyStepAverage
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPointwise
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyAverageGraph
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Discrete monotonicity for the source shifted operator. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyMonotoneGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyMonotoneDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := PParabolic.MixedGraph p hD) (F := ℝ) (𝕜' := ℝ)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_euler_monotone {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    {K : ℕ} (hK : 0 < K) (u : Fin K → PParabolic.MixedGraph p hD)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) :
    0 ≤ ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F s (u k)) k) t -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK
        (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F s
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK v s)) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK u t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let w := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK v
  have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_averaged_difference_pairing_nonnegative a b hab hK
    (fun k t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k))
    (fun k t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k))
    (fun k => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable hn p hD hDb F (u k))
    (fun k => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable hn p hD hDb F (w k))
    u w (fun k t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shifted_monotone hn p hD hDb F t (u k) (w k))
  apply le_trans h
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [] with t
  have he := congrFun (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_average_operator_average hn p hD hDb hab F hK v) t
  exact congrArg (fun z : StrongDual ℝ (PParabolic.MixedGraph p hD) =>
    (_ - z) _) he.symm

end Wiener.Resolutivity.Dirichlet
end
