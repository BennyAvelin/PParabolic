/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.EndpointSlice
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.EndpointTransfer
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9EndpointFinalModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- Endpoint identity for the localized level test of the actual obstacle-solution difference. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_localized_endpoint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uψ u v w : d.X) (Gψ du : d.XStar) (Hψ U V : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (k : ℝ) (hk : 0 ≤ k)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hUweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hV : ContinuousOn V (Icc 0 d.T)) (hV0 : V 0 = 0)
    (hVae : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v : ℝ → d.H))
    (hv : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val s).val.fst.val.fst x = max (((uψ-u).val s).val.snd x - k) 0)
    (hlevel : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val s = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨k, hk⟩ (-(uψ-u).val s))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hw : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t.val then v.val s else 0) :
    (∫ s, (Gψ-du).val s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖V t.val‖ ^ 2 := by
  have hslice := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_difference_endpoint_slice d uψ u v Gψ du Hψ U V gψ k hk
    hC3 hU hUae hUweak hV hV0 hVae hv t
  have htransfer := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_test_slice_transfer d (uψ-u) v w (Gψ-du) k hk t hlevel hw
  exact htransfer.trans hslice
end Wiener.Resolutivity.Obstacle
end
