/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition

/-! Proof of the bounded-superposition convergence theorem
`PParabolic.Analysis.memLp_and_tendsto_eLpNorm_superposition`; see
(manuscript, `lem:e5-superposition`). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Internal.TierA

/-- Assemble the bounded-superposition clauses to obtain the stated
convergence; see (manuscript, `lem:e5-superposition`). -/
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
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro j
    exact PParabolic.Analysis.Internal.memLp_superposition hm hc hb (hzs j)
      (ENNReal.ofReal q)
  · refine ⟨?_, ?_⟩
    · exact PParabolic.Analysis.Internal.memLp_superposition hm hc hb hzm
        (ENNReal.ofReal q)
    · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition
        hm hc hb hzs hzm hz hq

end PParabolic.Internal.TierA
