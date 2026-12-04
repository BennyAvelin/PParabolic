-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Analysis.Superposition.MemLpAndTendstoELpNormSuperposition.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Analysis

/-- Source (manuscript, `lem:e5-superposition`). -/
theorem memLp_and_tendsto_eLpNorm_superposition
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x))
    (hb : ∀ᵐ x ∂μ, ∀ r, |f x r| ≤ M)
    (zs : ℕ → X → ℝ) (z : X → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) μ)
    (hzm : AEStronglyMeasurable z μ)
    (hz : TendstoInMeasure μ zs atTop z) {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (fun x => f x (zs j x)) (ENNReal.ofReal q) μ) ∧
    MemLp (fun x => f x (z x)) (ENNReal.ofReal q) μ ∧
    Tendsto (fun j => eLpNorm (fun x => f x (zs j x) - f x (z x))
      (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.memLp_and_tendsto_eLpNorm_superposition (hq := hq) (hz := hz) (hzm := hzm) (hzs := hzs) (hb := hb) (hc := hc) (hm := hm) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Analysis
-- FROZEN_ANCHOR_SUFFIX_END
