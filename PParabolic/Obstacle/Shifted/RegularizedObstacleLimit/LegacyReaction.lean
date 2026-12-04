/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ReactionSupport
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_legacy_reaction_support {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ)
    (hepsilon : ∀ j, 0 < epsilon j)
    (uSource : ℕ → d.X) (duSource : ℕ → d.XStar)
    (muSource : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (USource : ℕ → ℝ → d.H)
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar)
    (du : d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y))
    (hC7Source : let C14Step2ReactionC7Output : Prop := (∀ j,
      ContinuousOn (USource j) (Set.Icc 0 d.T) ∧ USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y)) (Gm w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (uSource j) y - d.psiExtension y) * P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)); C14Step2ReactionC7Output)
    (hSourceMu : ∀ j, muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uSource j) y - d.psiExtension y))
    (hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedMu : ∀ k, muSeq k = muSource (subseq k))
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k))
    (hLimitEq : ∀ v : d.X,
      (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hTimeNonneg : ∀ k, 0 ≤
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hFluxNonneg : ∀ k, 0 ≤
      ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    let timeTerm : ℕ → ℝ := fun k =>
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
    let fluxTerm : ℕ → ℝ := fun k =>
      ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let reactionTerm : ℕ → ℝ := fun k =>
      ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    (∀ k, timeTerm k+fluxTerm k=reactionTerm k) ∧
      (∀ k, 0 ≤ reactionTerm k) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_reaction_support d P Gm epsilon subseq hepsilon uSource duSource muSource USource xiSource uSeq u duSeq du xiSeq xi muSeq mu hSourceFlux hC7Source hSourceMu hSelectedU hSelectedDu hSelectedMu hSelectedXi hLimitEq hTimeNonneg hFluxNonneg
end Wiener.Resolutivity.Obstacle
end
