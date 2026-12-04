/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Pairing identities for generic Euler cell averages. -/

@[expose] public section
open MeasureTheory
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- Evaluating a graph-dual cell average is the scalar average of its evaluations. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N)
    (hf : Integrable f ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)))
    (w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k w =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        ∫ t, f t w ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) := by
  change ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
    @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      (inferInstance : MeasurableSpace ℝ)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) f) w = _
  rw [smul_apply, smul_eq_mul]
  have hint := @ContinuousLinearMap.integral_apply ℝ ℝ
    (inferInstance : MeasurableSpace ℝ)
    ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) ℝ
    (inferInstance : RCLike ℝ)
    (inferInstance : NormedAddCommGroup ℝ)
    (inferInstance : NormedSpace ℝ ℝ) (inferInstance : NormedSpace ℝ ℝ)
    d.V (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) f hf w
  exact congrArg ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * ·) hint

end Wiener.Existence.Rothe
end
