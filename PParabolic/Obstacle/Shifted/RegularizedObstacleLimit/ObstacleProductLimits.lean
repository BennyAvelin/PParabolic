/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.TimeFluxSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.WeakReactionDual
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit

import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualLower
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_product_limits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hProduct : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hProductAE : ∀ k, hProduct k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => muSeq k y * (P (uSeq k) y - d.psiExtension y))
    (hProductNormLimit : Tendsto (fun k => ‖hProduct k‖) atTop (𝓝 0))
    (hWeakMu : ∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, muSeq k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :
    let muKObstacle : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y * (P (uSeq k) y - d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKFixed : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y * (P u y - d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muFixedObstacle : ℝ :=
      ∫ y, mu y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    Tendsto muKObstacle atTop (𝓝 0) ∧
      Tendsto muKFixed atTop (𝓝 muFixedObstacle) ∧
      MemLp (fun y => P u y-d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let muKObstacle : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y * (P (uSeq k) y - d.psiExtension y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muKFixed : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y * (P u y - d.psiExtension y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muFixedObstacle : ℝ :=
    ∫ y, mu y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hProductIntegral : Tendsto
      (fun k => ∫ y, hProduct k y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop (𝓝 0) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168c_integral_tendsto_zero (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hProduct hProductNormLimit
  have hObstacleProductIntegral (k : ℕ) :
      muKObstacle k = ∫ y, hProduct k y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    dsimp [muKObstacle]
    exact integral_congr_ae (hProductAE k).symm
  have hMuKObstacleLimit : Tendsto muKObstacle atTop (𝓝 0) :=
    hProductIntegral.congr' (Eventually.of_forall fun k =>
      (hObstacleProductIntegral k).symm)
  have hGapMemLpOne : MemLp
      (fun y => P u y-d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_one d P u
  let gapTest : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_one d P u).toLp
      (fun y => P u y-d.psiExtension y)
  have hGapTestAE : (gapTest : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => P u y-d.psiExtension y :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_one d P u).coeFn_toLp
  have hFixedTestIntegral :
      (∫ y, mu y * gapTest y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = muFixedObstacle := by
    dsimp [muFixedObstacle]
    apply integral_congr_ae
    filter_upwards [hGapTestAE] with y hy
    exact congrArg (fun z : ℝ => mu y*z) hy
  have hMuKFixedTest (k : ℕ) :
      (∫ y, muSeq k y * gapTest y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = muKFixed k := by
    dsimp [muKFixed]
    apply integral_congr_ae
    filter_upwards [hGapTestAE] with y hy
    exact congrArg (fun z : ℝ => muSeq k y*z) hy
  have hMuKFixedLimit : Tendsto muKFixed atTop (𝓝 muFixedObstacle) := by
    have hweak := hWeakMu gapTest
    have hweak' : Tendsto
        (fun k => ∫ y, muSeq k y * gapTest y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
        (𝓝 muFixedObstacle) := by
      simpa only [hFixedTestIntegral] using hweak
    exact hweak'.congr' (Eventually.of_forall hMuKFixedTest)
  exact ⟨hMuKObstacleLimit, hMuKFixedLimit, hGapMemLpOne⟩

end Wiener.Resolutivity.Obstacle
end
