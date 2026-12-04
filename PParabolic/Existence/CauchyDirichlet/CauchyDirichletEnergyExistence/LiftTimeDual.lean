/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The actual time derivative of the lift as a graph dual. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDualGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
/-- The lift derivative paired with the source graph-value component. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) : StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual p hD (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t)
/-- The dual is the actual spatial integral of the lift's time derivative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual p hD hDb F t v =
      ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).coeFn_toLp] with x hx
  change (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t) x * _ = _
  rw [hx]
/-- The graph-dual lift derivative is continuous in time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12LiftTimeDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual p hD hDb F) := by
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD).continuous.comp
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12LiftTimeDerivativeLp p hD hDb F)
end Wiener.Resolutivity.Dirichlet
end
