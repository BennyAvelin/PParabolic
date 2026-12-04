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

import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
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
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualLower
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_gap_limit_support {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hReactionNonneg : ∀ k,
      0 ≤ ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hMuCross : Tendsto
      (fun k => ∫ y, mu y * (P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0))
    (hMuKObstacleLimit : Tendsto
      (fun k => ∫ y, muSeq k y * (P (uSeq k) y-d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop (𝓝 0))
    (hMuKFixedLimit : Tendsto
      (fun k => ∫ y, muSeq k y * (P u y-d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
      (𝓝 (∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :
    let muKGap : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y * (P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKObstacle : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y * (P (uSeq k) y-d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKFixed : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y * (P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muFixedObstacle : ℝ :=
      ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    (∀ ε, 0 < ε → ∀ᶠ k in atTop, muKGap k > -ε) ∧
      (0 : EReal) ≤ Filter.liminf (fun k => (muKGap k : EReal)) atTop ∧
      (∀ k, muKGap k = muKObstacle k-muKFixed k) ∧
      Tendsto muKGap atTop (𝓝 (-muFixedObstacle)) := by
  let muKGap : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y * (P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muKObstacle : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y * (P (uSeq k) y-d.psiExtension y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muKFixed : ℕ → ℝ := fun k =>
    ∫ y, muSeq k y * (P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let muFixedObstacle : ℝ :=
    ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hGapDecomp (k : ℕ) : muKGap k =
      (∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y) ∂μ) +
        ∫ y, mu y*(P (uSeq k) y-P u y) ∂μ := by
    have hmuSeqDual : MemLp (muSeq k : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
      (Lp.memLp (muSeq k)).mono_exponent le_top
    have hmuDual : MemLp (mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
      (Lp.memLp mu).mono_exponent le_top
    have hmuDiff : MemLp (fun y => muSeq k y-mu y) p.dual.q μ :=
      (memLp_congr_ae (Lp.coeFn_sub (muSeq k) mu)).mp
        ((Lp.memLp (muSeq k-mu)).mono_exponent le_top)
    have hPdiff : MemLp (fun y => P (uSeq k) y-P u y) p.q μ :=
      (memLp_congr_ae (Lp.coeFn_sub (P (uSeq k)) (P u))).mp
        (Lp.memLp (P (uSeq k)-P u))
    have hreactionInt : Integrable
        (fun y => (muSeq k y-mu y)*(P (uSeq k) y-P u y)) μ :=
      hmuDiff.integrable_mul hPdiff
    have hcrossInt : Integrable
        (fun y => mu y*(P (uSeq k) y-P u y)) μ :=
      hmuDual.integrable_mul hPdiff
    have hpoint :
        (fun y => muSeq k y*(P (uSeq k) y-P u y)) =ᵐ[μ]
          (fun y => (muSeq k y-mu y)*(P (uSeq k) y-P u y) +
            mu y*(P (uSeq k) y-P u y)) := by
      filter_upwards with y
      ring
    dsimp [muKGap]
    calc
      (∫ y, muSeq k y*(P (uSeq k) y-P u y) ∂μ) =
          ∫ y, ((muSeq k y-mu y)*(P (uSeq k) y-P u y) +
            mu y*(P (uSeq k) y-P u y)) ∂μ := integral_congr_ae hpoint
      _ = (∫ y, (muSeq k y-mu y)*(P (uSeq k) y-P u y) ∂μ) +
          ∫ y, mu y*(P (uSeq k) y-P u y) ∂μ := integral_add hreactionInt hcrossInt
  have hMuKGapEventually : ∀ ε, 0 < ε → ∀ᶠ k in atTop, muKGap k > -ε := by
    intro ε hε
    have hCrossLower : ∀ᶠ k in atTop,
        (∫ y, mu y*(P (uSeq k) y-P u y) ∂μ) > -ε := by
      have h := hMuCross.eventually (Ioi_mem_nhds (show -ε < 0 by linarith))
      exact h
    filter_upwards [hCrossLower] with k hk
    have hk' : (∫ y, mu y*(P (uSeq k) y-P u y) ∂μ) > -ε := by
      simpa only [μ] using hk
    have hReaction' : 0 ≤
        ∫ y, (muSeq k y-mu y)*(P (uSeq k) y-P u y) ∂μ := by
      simpa only [μ] using hReactionNonneg k
    rw [hGapDecomp k]
    linarith
  have hGapLiminf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_liminf_nonneg muKGap hMuKGapEventually
  have hObstacleDecomp (k : ℕ) : muKGap k = muKObstacle k-muKFixed k := by
    have hMuSeqDual : MemLp (muSeq k : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
      (Lp.memLp (muSeq k)).mono_exponent le_top
    have hGapSeq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_q d P (uSeq k)
    have hGapLimit := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_q d P u
    have hObstacleInt : Integrable
        (fun y => muSeq k y*(P (uSeq k) y-d.psiExtension y)) μ :=
      hMuSeqDual.integrable_mul hGapSeq
    have hFixedSeqInt : Integrable
        (fun y => muSeq k y*(P u y-d.psiExtension y)) μ :=
      hMuSeqDual.integrable_mul hGapLimit
    have hpoint :
        (fun y => muSeq k y*(P (uSeq k) y-P u y)) =ᵐ[μ]
          (fun y => muSeq k y*(P (uSeq k) y-d.psiExtension y) -
            muSeq k y*(P u y-d.psiExtension y)) := by
      filter_upwards with y
      ring
    dsimp [muKGap, muKObstacle, muKFixed]
    calc
      (∫ y, muSeq k y*(P (uSeq k) y-P u y) ∂μ) =
          ∫ y, (muSeq k y*(P (uSeq k) y-d.psiExtension y) -
            muSeq k y*(P u y-d.psiExtension y)) ∂μ := integral_congr_ae hpoint
      _ = (∫ y, muSeq k y*(P (uSeq k) y-d.psiExtension y) ∂μ) -
          ∫ y, muSeq k y*(P u y-d.psiExtension y) ∂μ := integral_sub hObstacleInt hFixedSeqInt
  have hMuKGapLimit : Tendsto muKGap atTop (𝓝 (-muFixedObstacle)) := by
    have hdiff := hMuKObstacleLimit.sub hMuKFixedLimit
    simpa only [zero_sub] using hdiff.congr'
      (Eventually.of_forall fun k => (hObstacleDecomp k).symm)
  exact ⟨hMuKGapEventually, hGapLiminf, hObstacleDecomp, hMuKGapLimit⟩

end Wiener.Resolutivity.Obstacle
end
