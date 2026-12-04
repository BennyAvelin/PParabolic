/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener


/-! Quantitative Lp errors from the actual operator norm, and uniform convergence
under one common integral budget. This uses finite real p > 1, including p < 2.
The integrability obligations follow from MemLp and continuous linear maps. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener

variable {V H α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace α]

/-- The exact operator norm controls the pth-power integral. -/
theorem _root_.PParabolic.Analysis.Internal.integral_norm_rpow_comp_le_opNorm (p : PParabolic.Exponent) (μ : Measure α)
    (L : V →L[ℝ] H) (z : α → V) (hz : MemLp z p.q μ) :
    Integrable (fun t => ‖L (z t)‖ ^ p.val) μ ∧
    (∫ t, ‖L (z t)‖ ^ p.val ∂μ) ≤
      ‖L‖ ^ p.val * ∫ t, ‖z t‖ ^ p.val ∂μ := by
  have hq0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hqtop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hi : Integrable (fun t => ‖z t‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hz.integrable_norm_rpow hq0 hqtop
  have hLi : Integrable (fun t => ‖L (z t)‖ ^ p.val) μ := by
    simpa only [p.q_toReal, Function.comp_apply] using
      (L.comp_memLp' hz).integrable_norm_rpow hq0 hqtop
  refine ⟨hLi, ?_⟩
  calc
    (∫ t, ‖L (z t)‖ ^ p.val ∂μ) ≤
        ∫ t, ‖L‖ ^ p.val * ‖z t‖ ^ p.val ∂μ := by
      apply integral_mono hLi (hi.const_mul _)
      intro t
      calc
        ‖L (z t)‖ ^ p.val ≤ (‖L‖ * ‖z t‖) ^ p.val :=
          Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) p.pos.le
        _ = ‖L‖ ^ p.val * ‖z t‖ ^ p.val :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    _ = ‖L‖ ^ p.val * ∫ t, ‖z t‖ ^ p.val ∂μ := integral_const_mul _ _

/-- One common V budget gives a common error bound tending to zero, hence an
index uniform epsilon estimate. No pointwise bound on z is required. -/
theorem _root_.PParabolic.Analysis.Internal.uniform_integral_norm_rpow_comp_of_tendsto_opNorm
    (p : PParabolic.Exponent) (μ : Measure α) (L : ℕ → V →L[ℝ] H)
    (hL : Tendsto (fun m => ‖L m‖) atTop (𝓝 0))
    (z : ℕ → α → V) (hz : ∀ j, MemLp (z j) p.q μ)
    (A : ℝ) (hA : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂μ) ≤ A) :
    (∀ m j, (∫ t, ‖L m (z j t)‖ ^ p.val ∂μ) ≤ ‖L m‖ ^ p.val * A) ∧
    Tendsto (fun m => ‖L m‖ ^ p.val * A) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ j, (∫ t, ‖L m (z j t)‖ ^ p.val ∂μ) < ε := by
  have hbound (m j : ℕ) :
      (∫ t, ‖L m (z j t)‖ ^ p.val ∂μ) ≤ ‖L m‖ ^ p.val * A :=
    (PParabolic.Analysis.Internal.integral_norm_rpow_comp_le_opNorm p μ (L m) (z j) (hz j)).2.trans
      (mul_le_mul_of_nonneg_left (hA j) (Real.rpow_nonneg (norm_nonneg _) _))
  have hlim : Tendsto (fun m => ‖L m‖ ^ p.val * A) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow p.pos.ne', zero_mul] using
      (hL.rpow_const (Or.inr p.pos.le)).mul_const A
  refine ⟨hbound, hlim, ?_⟩
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm
  exact fun j => (hbound m j).trans_lt hm

end Wiener
