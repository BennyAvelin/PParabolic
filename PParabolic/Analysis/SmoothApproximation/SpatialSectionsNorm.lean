/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Analysis.UniformBoundInterpolation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import PParabolic.Analysis.QuadraticMidpointCauchy
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : α × β → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    (W : β → Lp E q μ)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] fun x => U (x,t)) :
    eLpNorm U q (μ.prod ν) = eLpNorm W q ν := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq]
  apply congrArg (fun z : ℝ≥0∞ => z^(1/q.toReal))
  rw [lintegral_prod_symm _ (hU.enorm.pow_const q.toReal)]
  apply lintegral_congr_ae
  filter_upwards [hsec] with t ht
  have he : ‖W t‖ₑ = eLpNorm (fun x => U (x,t)) q μ :=
    (Lp.enorm_def (W t)).trans (eLpNorm_congr_ae ht)
  rw [he,eLpNorm_eq_eLpNorm' hq0 hq]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hqpos

private theorem memLp_prod_of_Lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : α × β → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    {W : β → Lp E q μ} (hW : MemLp W q ν)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] fun x => U (x,t)) :
    MemLp U q (μ.prod ν) := by
  exact ⟨hU,(PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections hq hU W hsec).trans_lt hW.2⟩

end Wiener
end
