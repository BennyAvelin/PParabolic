-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Equation.API.FrozenPartitionAverage
public import PParabolic.Equation.Reaction.PositivePartitionAverageReactionConvergence.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Equation.Reaction
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- The literal positive-real-mesh formulation of the second source assertion. -/
theorem tendsto_eLpNorm_frozenPartitionAverage_sub_pos
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℝ → TimeIntervalPartition b T)
    (hmesh : ∀ h : ℝ, 0 < h → ∀ k : Fin (P h).count,
      (P h).point k.succ - (P h).point k.castSucc ≤ h)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℝ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (zs h) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs (𝓝[>] (0 : ℝ)) z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ h : ℝ, 0 < h → MemLp (frozenPartitionAverage (P h) f (zs h))
      (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun h => eLpNorm (fun y =>
      frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.tendsto_eLpNorm_frozenPartitionAverage_sub_pos (hq := hq) (hz := hz) (hzm := hzm) (hzs := hzs) (hg := hg) (hm := hm) (hmesh := hmesh) (hbt := hbt) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Equation.Reaction
-- FROZEN_ANCHOR_SUFFIX_END
