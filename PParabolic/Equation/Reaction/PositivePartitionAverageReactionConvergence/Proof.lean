/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Equation.API.FrozenPartitionAverage
import PParabolic.Equation.Evolution.FrozenReactionConvergence

/-! Proof of theorem `PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos` (manuscript, `lem:e5-superposition`).-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Internal.TierA
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.Equation.Reaction

/-- (manuscript, `lem:e5-superposition`): Expose the positive-real-mesh conclusion. -/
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
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun h => eLpNorm (fun y =>
      frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos_of_real_mesh
    μ hbt P hmesh f M hm hg zs z hzs hzm hz hq

end PParabolic.Internal.TierA
