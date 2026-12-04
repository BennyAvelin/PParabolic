/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Wiener
end Wiener
namespace Wiener.SobolevFoundations
end Wiener.SobolevFoundations

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Wiener.SobolevFoundations

/-- Finite q includes the endpoint q=1; no finite-dimensional target restriction. -/
private theorem lp_limit_eq_pointwise_limit {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} (_hq : 1 ≤ q) (_hqtop : q ≠ ⊤)
    (f : ℕ → α → E) (g h : α → E)
    (_hf : ∀ j, MemLp (f j) q μ) (_hg : MemLp g q μ)
    (_hh : AEStronglyMeasurable h μ)
    (_hLp : Tendsto (fun j => eLpNorm (fun x => f j x - g x) q μ) atTop (𝓝 0))
    (_hae : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (h x))) : h =ᵐ[μ] g := by
  exact (tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun j => (_hf j).1) _hae)
    (tendstoInMeasure_of_tendsto_eLpNorm
      ((zero_lt_one.trans_le _hq).ne') (fun j => (_hf j).1) _hg.1 _hLp))

/-- The exact finite-sum Minkowski estimate, retaining q=1. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevFoundations.finite_minkowski {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ≥0∞} (_hq : 1 ≤ q)
    (s : Finset ι) (f : ι → α → E) (_hf : ∀ j ∈ s, MemLp (f j) q μ) :
    eLpNorm (fun x => ∑ j ∈ s, f j x) q μ ≤ ∑ j ∈ s, eLpNorm (f j) q μ := by
  have heq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
    funext x
    simp only [Finset.sum_apply]
  rw [heq]
  exact eLpNorm_sum_le (fun j hj => (_hf j hj).1) _hq

/-- Jensen for the actual normalized Bochner average on a positive finite set. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevFoundations.norm_average_rpow_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {s : Set α} (_hs : MeasurableSet s)
    (_hpos : 0 < μ s) (_hfinite : μ s < ⊤)
    (q : ℝ) (_hq : 1 ≤ q) (f : α → E) (_hf : MemLp f (ENNReal.ofReal q) (μ.restrict s)) :
    ‖((μ s).toReal)⁻¹ • (∫ x in s, f x ∂μ)‖ ^ q ≤
      ((μ s).toReal)⁻¹ * (∫ x in s, ‖f x‖ ^ q ∂μ) := by
  have hqpos : 0 < q := zero_lt_one.trans_le _hq
  let _ : IsFiniteMeasure (μ.restrict s) := ⟨by
    simpa only [Measure.restrict_apply_univ] using _hfinite⟩
  have hfint : Integrable f (μ.restrict s) := _hf.integrable (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal _hq)
  have hpow : Integrable (fun x => ‖f x‖ ^ q) (μ.restrict s) := by
    have h := _hf.norm_rpow (ENNReal.ofReal_pos.mpr hqpos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hqpos.le] using (memLp_one_iff_integrable.mp h)
  have hj := (convexOn_rpow _hq).map_set_average_le
    ((continuous_id.rpow_const (fun x => Or.inr hqpos.le)).continuousOn)
    isClosed_Ici _hpos.ne' _hfinite.ne
    (ae_of_all _ (fun x => norm_nonneg (f x))) hfint.norm hpow
  simp only [average_eq, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hj
  apply (Real.rpow_le_rpow (norm_nonneg _) ?_ hqpos.le).trans hj
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

end Wiener.SobolevFoundations