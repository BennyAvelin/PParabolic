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
public import PParabolic.Equation.Reaction.PartitionAverageReactionConvergence.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Equation.Reaction
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- Source (manuscript, `lem:e5-superposition`). -/
theorem tendsto_eLpNorm_frozenPartitionAverage_sub
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℕ → TimeIntervalPartition b T)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℕ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (frozenPartitionAverage (P j) f (zs j)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      frozenPartitionAverage (P j) f (zs j) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) atTop (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.tendsto_eLpNorm_frozenPartitionAverage_sub (hq := hq) (hz := hz) (hzm := hzm) (hzs := hzs) (hg := hg) (hm := hm) (hmesh := hmesh) (hzero := hzero) (hh := hh) (hbt := hbt) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Equation.Reaction
-- FROZEN_ANCHOR_SUFFIX_END
