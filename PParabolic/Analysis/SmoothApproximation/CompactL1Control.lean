/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LpDuality.InnerPairing
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.FiniteLpConvergence
public import PParabolic.Analysis.SmoothApproximation.RangePreservingMollifier
public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.LpSections
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

private theorem memLp_bounded_pointwise_smul {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞}
    {c : α → ℝ} {f : α → X} (hc : AEStronglyMeasurable c μ) (hf : MemLp f q μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, |c x| ≤ C) :
    MemLp (fun x => c x • f x) q μ := by
  apply (hf.norm.const_mul C).of_le (hc.smul hf.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖c x • f x‖ ≤ ‖C*‖f x‖‖
  rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_compact_multiplier_sub_one {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a : ℕ → PParabolic.Space n → ℝ} {f : PParabolic.Space n → ℝ}
    (ha : ∀ k, MemLp (a k) p.q (volume.restrict D)) (hf : MemLp f p.q (volume.restrict D))
    (hlim : Tendsto (fun k => eLpNorm (fun x => a k x-f x) p.q (volume.restrict D)) atTop (𝓝 0))
    {χ : PParabolic.Space n → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) :
    Tendsto (fun k => eLpNorm (fun x => χ x*(a k x-f x)) 1 (volume.restrict D)) atTop (𝓝 0) := by
  let μ := (volume : Measure (PParabolic.Space n)).restrict D
  let K := tsupport χ
  have hK : IsCompact K := hcχ.isCompact
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (Measure.restrict_apply_le _ _))
  have hχm : AEStronglyMeasurable χ (μ.restrict K) := hχ.aestronglyMeasurable
  have hmulm (k : ℕ) : MemLp (fun x => χ x*(a k x-f x)) p.q (μ.restrict K) := by
    exact Wiener.memLp_bounded_pointwise_smul (C := 1) hχm (((ha k).sub hf).mono_measure Measure.restrict_le_self)
      (by norm_num) (Eventually.of_forall fun x => by rw [abs_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)
  have hsmall : Tendsto (fun k => eLpNorm (fun x => χ x*(a k x-f x)) p.q (μ.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro k
    exact (eLpNorm_mono (hmulm k).aestronglyMeasurable (fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hχ01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2)).trans
        (eLpNorm_restrict_le _ _ _ _)
  have hsmall1 := PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent (μ.restrict K) p
    (fun k x => χ x*(a k x-f x)) (fun _ => 0) hmulm MemLp.zero
    (by simpa only [sub_zero] using hsmall)
  apply hsmall1.congr
  intro k
  simp only [sub_zero]
  have he := eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x => χ x*(a k x-f x))
    (p := (1 : ℝ≥0∞)) (μ := μ) hK.measurableSet.nullMeasurableSet
  have hfunc : K.indicator (fun x => χ x*(a k x-f x)) = fun x => χ x*(a k x-f x) := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  rw [hfunc] at he
  exact he.symm

theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_bounded_smul_zero {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞}
    {c : ℕ → α → ℝ} {f : ℕ → α → X} {C : ℝ}
    (hb : ∀ k, ∀ᵐ x ∂μ, |c k x| ≤ C)
    (hm : ∀ k, AEStronglyMeasurable (fun x => c k x • f k x) μ)
    (hl : Tendsto (fun k => eLpNorm (f k) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => c k x • f k x) q μ) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hl (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ht) (fun _ => zero_le)
  intro k
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm k)
  filter_upwards [hb k] with x hx
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_add_zero {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : ℕ → α → X} (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hg : ∀ k, AEStronglyMeasurable (g k) μ)
    (hlf : Tendsto (fun k => eLpNorm (f k) q μ) atTop (𝓝 0))
    (hlg : Tendsto (fun k => eLpNorm (g k) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => f k x+g k x) q μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlf.add hlg) (fun _ => zero_le)
  exact fun _ => eLpNorm_add_le hq

end Wiener
end
