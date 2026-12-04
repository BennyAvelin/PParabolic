/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_RN_map_agreement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let hC10GradientMaps := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose hC10GradientMaps
    (∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d).toLinearMap.toFun w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (Pmap w : PParabolic.Space n × ℝ → ℝ)) ∧
    (∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d).toLinearMap.toFun w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (Gmap w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)) := by
  intro Pmap hGrad Gmap
  constructor
  · intro w
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections d w _ _
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d w) ((Classical.choose_spec hGrad).1 w)
  · intro w
    have hSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d) w
    have hRaw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity d Gmap
      (Classical.choose_spec hGrad).2.1 w
    exact Lp.ext_iff.mp (hSource.trans hRaw.symm)
end Wiener.Resolutivity.Obstacle
end
