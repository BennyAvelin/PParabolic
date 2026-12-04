/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap
  exact (Classical.choose_spec (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d))).1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap
  exact (Classical.choose_spec (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d))).2.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_value_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let F := Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
    ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (F.toLinearMap.toFun w) (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x := by
  exact (Classical.choose_spec
    (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2).1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_coefficient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let h := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
  let h := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hres := (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.1
  change h =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact hres

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_q_representative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => d.q y := by
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
    (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] fun y => d.q y
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d

end Wiener.Resolutivity.Obstacle
end
