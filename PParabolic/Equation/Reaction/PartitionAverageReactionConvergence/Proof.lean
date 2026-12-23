/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Equation.API.FrozenPartitionAverage
import PParabolic.Equation.Evolution.FrozenReactionAverages
import PParabolic.Equation.Evolution.FrozenReactionConvergence
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.ProductAveraging

/-! Proof of theorem `PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Internal.TierA
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.Equation.Reaction

/-- For q ≥ 1 and bounded scalar-continuous reactions with almost-everywhere strongly measurable
fixed-input sections, the frozen partition averages and the limit reaction at the given
measurable inputs lie in L^q, and the averages converge to that reaction in L^q under the stated
mesh and input convergence hypotheses. -/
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
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      frozenPartitionAverage (P j) f (zs j) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) atTop (𝓝 0) := by
  -- The mesh estimate and convergence of `h` suffice for the tail estimate.
  have _hpositive := hh
  refine ⟨?_, ?_⟩
  · intro j
    exact PParabolic.Equation.Reaction.memLp_frozenPartitionAverage μ (P j) f M hm hg
      (hzs j) (ENNReal.ofReal q)
  · refine ⟨?_, ?_⟩
    · exact PParabolic.Analysis.Internal.memLp_superposition hm
        (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2) hzm
        (ENNReal.ofReal q)
    · exact PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_of_tendstoInMeasure
        μ hbt P h hzero hmesh f M hm hg zs z hzs hzm hz hq

end PParabolic.Internal.TierA
