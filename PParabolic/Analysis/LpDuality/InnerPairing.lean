/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PParabolic.Analysis.Monotone.Nemytskii.Utilities
namespace Wiener
end Wiener


/-! Continuous Lp pairings and their Holder integrability. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- The genuine continuous bilinear integral pairing of the two Lp spaces. -/
noncomputable def _root_.PParabolic.Analysis.Internal.fluxLpPairing (p : PParabolic.Exponent) :
    Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ →L[ℝ] ℝ := by
  letI := p.holder_conjugate.symm
  exact (innerSL ℝ).lpPairing μ p.dual.q p.q

theorem _root_.PParabolic.Analysis.Internal.fluxLpPairing_apply (p : PParabolic.Exponent)
    (f : Lp (PParabolic.HilbertVec n) p.dual.q μ) (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Analysis.Internal.fluxLpPairing p f u = ∫ x, inner ℝ (f x) (u x) ∂μ := by
  have := p.holder_conjugate.symm
  exact ContinuousLinearMap.lpPairing_eq_integral _ _ _

/-- Holder integrability, with no finite-measure or nonzero-dimension premise. -/
theorem _root_.PParabolic.Analysis.Internal.integrable_dual_inner (p : PParabolic.Exponent) {f u : α → PParabolic.HilbertVec n}
    (hf : MemLp f p.dual.q μ) (hu : MemLp u p.q μ) :
    Integrable (fun x => inner ℝ (f x) (u x)) μ := by
  have := p.holder_conjugate
  exact (hf.norm.integrable_mul hu.norm).mono' (hf.aestronglyMeasurable.inner hu.aestronglyMeasurable)
    (ae_of_all μ fun x => norm_inner_le_norm _ _)

end Wiener
