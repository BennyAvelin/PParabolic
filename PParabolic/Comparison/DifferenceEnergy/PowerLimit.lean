/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.SourceL2Averages
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.Equation.Weak.Renormalized.GradientLimits
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- A bounded power pairing is continuous along actual strong L2 values.
The power-work limit follows from Holder, not a limit hypothesis. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_integral_bounded_power {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ws : ℕ → α → ℝ} {w e : α → ℝ}
    (hws : ∀ k, MemLp (ws k) 2 μ) (hw : MemLp w 2 μ)
    {A ell B : ℝ} (hell : 2 ≤ ell)
    (hbs : ∀ k, ∀ᵐ y ∂μ, 0 ≤ ws k y ∧ ws k y ≤ A)
    (hb : ∀ᵐ y ∂μ, 0 ≤ w y ∧ w y ≤ A)
    (he : AEStronglyMeasurable e μ) (heB : ∀ᵐ y ∂μ, ‖e y‖ ≤ B)
    (ht : Tendsto (fun k => eLpNorm (ws k-w) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, (ws k y)^ell*e y ∂μ) atTop
      (𝓝 (∫ y, (w y)^ell*e y ∂μ)) := by
  obtain ⟨G,hG,hG0,⟨C,hC⟩,hGeq⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension (ell-1) A (by linarith)
  have hLip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hC
  have hem : MemLp e ∞ μ := memLp_top_of_bound he B heB
  have hps (k : ℕ) := PParabolic.Comparison.Internal.memLp_two_bounded_power μ (hws k) (by linarith : 1 ≤ ell-1) (hbs k)
  have hp := PParabolic.Comparison.Internal.memLp_two_bounded_power μ hw (by linarith : 1 ≤ ell-1) hb
  have hms (k : ℕ) : MemLp (fun y => (ws k y)^(ell-1)*e y) 2 μ := (hps k).fun_mul hem
  have hm : MemLp (fun y => (w y)^(ell-1)*e y) 2 μ := hp.fun_mul hem
  have hmt : Tendsto (fun k => eLpNorm (fun y =>
      (ws k y)^(ell-1)*e y-(w y)^(ell-1)*e y) 2 μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ht
      (C := (max 1 B)*(Real.toNNReal C : ℝ))
    intro k
    filter_upwards [hbs k,hb,heB] with y hky hy hey
    have hnorm : ‖(ws k y)^(ell-1)-(w y)^(ell-1)‖ ≤
        (Real.toNNReal C : ℝ)*‖ws k y-w y‖ := by
      rw [← (hGeq (ws k y) hky).1,← (hGeq (w y) hy).1]
      exact hLip.norm_sub_le _ _
    calc
      _ = ‖(ws k y)^(ell-1)-(w y)^(ell-1)‖*‖e y‖ := by rw [← sub_mul,norm_mul]
      _ ≤ ((Real.toNNReal C : ℝ)*‖ws k y-w y‖)*(max 1 B) :=
        mul_le_mul hnorm (hey.trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
      _ = _ := by change _ = (max 1 B)*(Real.toNNReal C : ℝ)*‖ws k y-w y‖;ring
    exact fun k => ((hms k).sub hm).aestronglyMeasurable
  have hlim := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm hws hms hw hm ht hmt
  have hseq (k : ℕ) : (∫ y, ws k y*((ws k y)^(ell-1)*e y) ∂μ) =
      ∫ y, (ws k y)^ell*e y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hbs k] with y hy
    have hh := Real.rpow_add_of_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ ell-1)
    rw [show (1:ℝ)+(ell-1)=ell by ring,Real.rpow_one] at hh
    rw [← mul_assoc,← hh]
  have hzero : (∫ y, w y*((w y)^(ell-1)*e y) ∂μ) = ∫ y, (w y)^ell*e y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hb] with y hy
    have hh := Real.rpow_add_of_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ ell-1)
    rw [show (1:ℝ)+(ell-1)=ell by ring,Real.rpow_one] at hh
    rw [← mul_assoc,← hh]
  simpa only [hseq,hzero] using hlim
end Wiener
