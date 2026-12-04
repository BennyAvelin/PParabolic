/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source Euler knots, chosen successively for each finite partition. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- A single source Euler step, for the fixed preceding knot. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_euler_step {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (hN : 0 < N) (k : Fin N) (prev : PParabolic.MixedGraph p hD) :
    ∃ w : PParabolic.MixedGraph p hD,
    let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t w ∂μ =
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD prev) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_steps hn p
  let c := Classical.choose H
  let HC := Classical.choose_spec H
  let C := Classical.choose HC
  have Hspec := Classical.choose_spec HC
  have Hdata := Hspec.2.2 D hD hDb a b hab F
  have Hsteps := Hdata.2.2.2.2.2.2.2.2
  let C0 := Classical.choose Hsteps
  have Hstep := (Classical.choose_spec Hsteps).2 N hN k
  exact Hstep.2.2.2.2.2 prev

end Wiener.Resolutivity.Dirichlet
end
