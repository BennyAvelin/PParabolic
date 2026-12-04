/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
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
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.TimeFluxSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.WeakReactionDual
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit

import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cReactionXStarSpace d)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_reaction_support {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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
  let timeTerm : ℕ → ℝ := fun k =>
    (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let fluxTerm : ℕ → ℝ := fun k =>
    ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let reactionTerm : ℕ → ℝ := fun k =>
    ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hPenEq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_selected_penalty_equation d P Gm epsilon subseq
    uSource duSource muSource USource xiSource uSeq u duSeq xiSeq muSeq
    hSourceFlux hC7Source hSourceMu hSelectedU hSelectedDu hSelectedMu hSelectedXi
  have hSubtract := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_subtract_equations d P Gm uSeq u duSeq du
    xiSeq xi muSeq mu (fun k => by
      have hC10 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d (epsilon 0) (hepsilon 0)
        (P (uSeq k-u)) (Gm (uSeq k-u))
      simpa only using hC10.2.2.2.1) hPenEq hLimitEq
  have hIdentity : ∀ k, timeTerm k+fluxTerm k=reactionTerm k := by
    intro k
    dsimp [timeTerm, fluxTerm, reactionTerm]
    exact hSubtract k
  have hReactionNonneg : ∀ k, 0 ≤ reactionTerm k := by
    intro k
    rw [← hIdentity k]
    have ht : 0 ≤ timeTerm k := hTimeNonneg k
    have hf : 0 ≤ fluxTerm k := hFluxNonneg k
    exact add_nonneg ht hf
  exact ⟨hIdentity, hReactionNonneg⟩

end Wiener.Resolutivity.Obstacle
end
