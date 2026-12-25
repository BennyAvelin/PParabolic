/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moments
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Necessity

/-- The finite source exponent gives an exact norm/moment identity even
before finiteness has been proved; no toReal fallback is used. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.eLpNorm_rpow_source_exponent {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent) (f : α → E)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f p.q μ)^p.val = ∫⁻ x, ‖f x‖ₑ^p.val ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := p.q) (by exact (ENNReal.ofReal_pos.mpr p.pos).ne') (by exact ENNReal.ofReal_ne_top) hf,p.q_toReal,
    ← ENNReal.rpow_mul,one_div_mul_cancel p.pos.ne',ENNReal.rpow_one]
end Wiener.Necessity
