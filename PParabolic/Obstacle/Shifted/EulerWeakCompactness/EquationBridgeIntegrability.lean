/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_canonical_integral_split {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (u v : d.X) :
    (∫ y, inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) *
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    (∫ y, inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
    (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) *
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let Pmap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
  let Gmap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hParts := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d epsilon he (Pmap u) (Gmap u)
  have hFlux : Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hParts.1 (Lp.memLp (Gmap v))
  have hPenaltyDual : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Pmap u y - d.psiExtension y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hParts.2.1.mono_exponent le_top
  have hPenalty : Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Pmap u y - d.psiExtension y) * Pmap v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hPenaltyDual.integrable_mul (Lp.memLp (Pmap v))
  have hBetaEq (y : PParabolic.Space n × ℝ) (s : ℝ) :
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y s := by
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s = -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
          min (max (-s) 0 / epsilon) 1 := rfl
      _ = -(fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y *
          min (max (-s) 0 / epsilon) 1 := rfl
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y s :=
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y s).symm
  have hIntegral :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pmap u y - d.psiExtension y) * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Pmap u y - d.psiExtension y) * Pmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => congrArg (fun z : ℝ =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
        z * Pmap v y) (hBetaEq y (Pmap u y - d.psiExtension y)).symm)
  exact hIntegral.trans (integral_add hFlux hPenalty)

end Wiener.Resolutivity.Obstacle
end
