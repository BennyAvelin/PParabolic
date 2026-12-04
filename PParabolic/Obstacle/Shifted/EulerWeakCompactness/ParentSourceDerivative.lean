/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_derivative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7
  have hDerivative := hC7.2.2.2.1
  have hTimeRep := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u
  intro w φ hφ hc hs
  have hSource := hDerivative w φ hφ hc hs
  have hIntegral :
      (∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    apply integral_congr_ae
    filter_upwards [hTimeRep] with t ht
    exact congrArg (fun z : d.H =>
      inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t) ht
  exact hSource.trans (congrArg (fun z : ℝ => -z) hIntegral)

end Wiener.Resolutivity.Obstacle
end
