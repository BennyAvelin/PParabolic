/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerCellPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Evaluation of the source Euler cell average on the original graph space. -/
@[expose] public section
open MeasureTheory Filter
namespace Wiener.Resolutivity.Obstacle

/-- The average of the actual source operator acts by the averaged source pairing. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k w =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        ∫ t, (∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
          ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  have hi := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he v).mono_measure
    (Measure.restrict_le_self : (PParabolic.FunctionSpaces.timeMeasure d.T).restrict
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) ≤ PParabolic.FunctionSpaces.timeMeasure d.T)
  have hae := ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aePairing d epsilon he v)
  change ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
    @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
      (inferInstance : MeasurableSpace ℝ)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v)) w = _
  rw [smul_apply, smul_eq_mul]
  have hint := @ContinuousLinearMap.integral_apply ℝ ℝ
    (inferInstance : MeasurableSpace ℝ)
    ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) ℝ
    (inferInstance : RCLike ℝ)
    (inferInstance : NormedAddCommGroup ℝ)
    (inferInstance : NormedSpace ℝ ℝ) (inferInstance : NormedSpace ℝ ℝ)
    d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) hi w
  apply congrArg ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ * ·)
  refine hint.trans ?_
  apply integral_congr_ae
  filter_upwards [hae] with t ht
  exact (ht w).2

end Wiener.Resolutivity.Obstacle
end
