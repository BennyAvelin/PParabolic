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

import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ReactionSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleProductLimits
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.GapLimitSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ReactionVanishesOffContact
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_part2_support {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hProduct : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hProductAE : ∀ k, hProduct k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => muSeq k y*(P (uSeq k) y-d.psiExtension y))
    (hProductNormLimit : Tendsto (fun k => ‖hProduct k‖) atTop (𝓝 0))
    (hWeakMu : ∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, muSeq k y*g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, mu y*g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))
    (hReactionNonneg : ∀ k,
      0 ≤ ∫ y, (muSeq k y-mu y)*(P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hMuCross : Tendsto
      (fun k => ∫ y, mu y*(P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0))
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y)
    (hMuBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) :
    let muKGap : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKObstacle : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P (uSeq k) y-d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKFixed : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muFixedObstacle : ℝ :=
      ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    (∀ ε, 0 < ε → ∀ᶠ k in atTop, muKGap k > -ε) ∧
      (0 : EReal) ≤ Filter.liminf (fun k => (muKGap k:EReal)) atTop ∧
      (∀ k, muKGap k=muKObstacle k-muKFixed k) ∧
      Tendsto muKObstacle atTop (𝓝 0) ∧
      Tendsto muKFixed atTop (𝓝 muFixedObstacle) ∧
      Tendsto muKGap atTop (𝓝 (-muFixedObstacle)) ∧
      MemLp (fun y => P u y-d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      muFixedObstacle ≤ 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P u y-d.psiExtension y) ∧
      (∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)=0 ∧
      (mu : PParabolic.Space n × ℝ → ℝ)*(fun y => P u y-d.psiExtension y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun _ => 0) := by
  let muKGap : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y*(P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muKObstacle : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y*(P (uSeq k) y-d.psiExtension y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muKFixed : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muFixedObstacle : ℝ :=
    ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hProducts := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_product_limits d P uSeq u muSeq mu
    hProduct hProductAE hProductNormLimit hWeakMu
  rcases hProducts with ⟨hMuKObstacleLimit, hMuKFixedLimit, hGapMemLpOne⟩
  have hGapSupport := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_gap_limit_support d P uSeq u muSeq mu
    hReactionNonneg hMuCross hMuKObstacleLimit hMuKFixedLimit
  rcases hGapSupport with ⟨hMuKGapEventually, hGapLiminf,
    hObstacleDecomp, hMuKGapLimit⟩
  have hContact := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_contact_zero_support d P u mu muKGap
    hMuKGapEventually hMuKGapLimit hObstacle hMuBounds
  rcases hContact with ⟨hMuFixedNonpos, hMuAE, hGapAE,
    hFixedIntegralZero, hContactAE⟩
  exact ⟨hMuKGapEventually, hGapLiminf, hObstacleDecomp,
    hMuKObstacleLimit, hMuKFixedLimit, hMuKGapLimit, hGapMemLpOne,
    hMuFixedNonpos, hMuAE, hGapAE, hFixedIntegralZero, hContactAE⟩

end Wiener.Resolutivity.Obstacle
end
