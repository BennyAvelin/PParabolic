/- Copyright (c) madvorak. Licensed under the Apache License, Version 2.0. -/
-- Adapted from madvorak/nemytskii-lebesgue @6687de3845e3111c6ed14c2ce0b001afb9eb0a7f NemytskiiLebesgue/Nemytskii.lean (Apache-2.0)
module

public import PParabolic.Analysis.Monotone.Nemytskii.Continuity

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

private theorem Function.IsCaratheodory.nonneg_integral_nemytskii_sub_nemytskii_inner_memLp_sub_memLp_of_monotone_of_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Ω → E → E} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {a : Ω → ℝ} (haq : MemLp a ↱q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω ∂μ, ∀ ξ : E, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q))
    (hf0 : ∀ᵐ ω ∂μ, ∀ s t : E, ⟪f ω s - f ω t, s - t⟫ ≥ 0)
    {u : Ω → E} (hup : MemLp u ↱p μ)
    {v : Ω → E} (hvp : MemLp v ↱p μ) :
    Integrable (fun ω : Ω => ⟪f ω (u ω) - f ω (v ω), u ω - v ω⟫) μ ∧
    0 ≤ ∫ ω : Ω, ⟪f ω (u ω) - f ω (v ω), u ω - v ω⟫ ∂μ := by
  constructor
  · apply (PParabolic.Analysis.Internal.Real.HolderConjugate.integrable_memLp_inner_memLp (hpq := hpq))
    · apply MemLp.sub <;> apply hf.memLp_nemytskii_of_growth_of_holderConjugate hpq haq hC hfaCpq <;> assumption
    · exact MemLp.sub hup hvp
  · apply integral_nonneg_of_ae
    filter_upwards [hf0] with ω hω
    exact hω (u ω) (v ω)

private theorem Function.IsCaratheodory.nonneg_integral_nemytskii_sub_nemytskii_mul_memLp_sub_memLp_of_monotone_of_growth_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ → ℝ} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {a : Ω → ℝ} (haq : MemLp a ↱q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω ∂μ, ∀ ξ : ℝ, |f ω ξ| ≤ |a ω| + C * |ξ| ^ (p / q))
    (hf0 : ∀ᵐ ω ∂μ, ∀ s t : ℝ, (f ω s - f ω t) * (s - t) ≥ 0)
    {u : Ω → ℝ} (hup : MemLp u ↱p μ)
    {v : Ω → ℝ} (hvp : MemLp v ↱p μ) :
    Integrable (fun ω : Ω => (f ω (u ω) - f ω (v ω)) * (u ω - v ω)) μ ∧
    0 ≤ ∫ ω : Ω, (f ω (u ω) - f ω (v ω)) * (u ω - v ω) ∂μ := by
  simp only [←PParabolic.Analysis.Internal.inner_eq_mul]
  refine (Function.IsCaratheodory.nonneg_integral_nemytskii_sub_nemytskii_inner_memLp_sub_memLp_of_monotone_of_growth (hf := hf) hpq haq hC hfaCpq ?_ hup hvp)
  simpa only [PParabolic.Analysis.Internal.inner_eq_mul] using hf0
