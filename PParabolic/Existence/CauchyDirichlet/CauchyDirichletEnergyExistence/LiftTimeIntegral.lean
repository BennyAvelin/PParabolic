/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftTimeDualMemLp
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Integrability of the actual lift derivative against a source test. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The spatial source pairing with the lift derivative is time-integrable. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_pairing_integrable {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable (fun t => ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * (v t).val.fst.val.fst x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_dual_memLp hn p hD hDb F) hv
  apply hi.congr
  filter_upwards with t
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual_apply p hD hDb F t (v t)
end Wiener.Resolutivity.Dirichlet
end
