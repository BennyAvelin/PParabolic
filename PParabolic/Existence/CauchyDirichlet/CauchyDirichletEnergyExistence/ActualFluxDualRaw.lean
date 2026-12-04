/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxDualIntegrate
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxOperatorCoe
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Literal time pairing of the fixed source nonlinear flux. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12DualRawGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The actual source-time dual acts by the literal shifted-flux integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual_apply {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u) (hv.toLp v) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let U := hu.toLp u
  let V := hv.toLp v
  have h₁ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual_integral hn p hD hDb F U V
  have h₂ : (∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F U) t (V t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator_coe hn p hD hDb F u hu, hv.coeFn_toLp] with t ht ht'
    exact congrArg₂ (fun L : StrongDual ℝ (PParabolic.MixedGraph p hD) =>
      fun w : PParabolic.MixedGraph p hD => L w) ht ht'
  exact h₁.trans h₂

end Wiener.Resolutivity.Dirichlet
end
