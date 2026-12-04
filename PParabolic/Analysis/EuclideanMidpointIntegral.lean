/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Local Wiener proof of the integrated Euclidean midpoint criterion. -/
module

public import PParabolic.Analysis.EuclideanMidpoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener


/-! Integrated Euclidean midpoint estimates for arbitrary measures and all
finite exponents greater than one. Constants precede the fields and measure. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- Finite vector `Lᵖ` membership makes the genuine Euclidean norm power integrable. -/
theorem _root_.PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {f : α → PParabolic.HilbertVec n} (hf : MemLp f p.q μ) :
    Integrable (fun x => ‖f x‖ ^ p.val) μ := by
  have hq0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hqtop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  simpa only [p.q_toReal] using hf.integrable_norm_rpow hq0 hqtop

/-- Integrability of the normalized, literal Euclidean midpoint defect. -/
theorem _root_.PParabolic.Analysis.Internal.integrable_euclidean_midpoint_defect
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {f g : α → PParabolic.HilbertVec n}
    (hf : MemLp f p.q μ) (hg : MemLp g p.q μ) :
    Integrable (fun x => PParabolic.Analysis.Internal.euclideanMidpointDefect p (f x) (g x)) μ := by
  have hmid : MemLp (fun x => (1 / 2 : ℝ) • (f x + g x)) p.q μ :=
    (hf.add hg).const_smul (1 / 2 : ℝ)
  have hfi := (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hf).div_const p.val
  have hgi := (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hg).div_const p.val
  have hmi := (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hmid).div_const p.val
  exact ((hfi.add hgi).div_const 2).sub hmi

/-- The pointwise modulus integrates with a constant independent of the measure
and fields. Both sides are integrable before integral monotonicity is applied. -/
theorem _root_.PParabolic.Analysis.Internal.exists_integrated_euclidean_midpoint_modulus
    {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
      (f g : α → PParabolic.HilbertVec n), MemLp f p.q μ → MemLp g p.q μ →
      (∫ x, ‖f x - g x‖ ^ p.val ∂μ) ≤
        ε * ((∫ x, ‖f x‖ ^ p.val ∂μ) + ∫ x, ‖g x‖ ^ p.val ∂μ) +
          C * ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f x) (g x) ∂μ := by
  obtain ⟨C, hC, hmod⟩ := PParabolic.Analysis.Internal.exists_euclidean_midpoint_modulus (n := n) p ε hε
  refine ⟨C, hC, ?_⟩
  intro α _ μ f g hf hg
  have hfi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hf
  have hgi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hg
  have hdi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (hf.sub hg)
  have hdef := PParabolic.Analysis.Internal.integrable_euclidean_midpoint_defect p hf hg
  calc
    _ ≤ ∫ x, ε * (‖f x‖ ^ p.val + ‖g x‖ ^ p.val) +
        C * PParabolic.Analysis.Internal.euclideanMidpointDefect p (f x) (g x) ∂μ :=
      integral_mono hdi (((hfi.add hgi).const_mul ε).add (hdef.const_mul C))
        (fun x => hmod (f x) (g x))
    _ = (∫ x, ε * (‖f x‖ ^ p.val + ‖g x‖ ^ p.val) ∂μ) +
        ∫ x, C * PParabolic.Analysis.Internal.euclideanMidpointDefect p (f x) (g x) ∂μ := by
      exact integral_add ((hfi.add hgi).const_mul ε) (hdef.const_mul C)
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_add hfi hgi]

/-- Uniform integrated energy bounds and vanishing integrated midpoint defects
force the integrated Euclidean difference energy to zero, along any filter. -/
theorem _root_.PParabolic.Analysis.Internal.integrated_euclidean_difference_tendsto_zero
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (l : Filter β) (f g : β → α → PParabolic.HilbertVec n)
    (hf : ∀ k, MemLp (f k) p.q μ) (hg : ∀ k, MemLp (g k) p.q μ)
    (hEnergyBound : ∃ B : ℝ, ∀ k,
      (∫ x, ‖f k x‖ ^ p.val ∂μ) + ∫ x, ‖g k x‖ ^ p.val ∂μ ≤ B)
    (hDefect : Tendsto (fun k =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f k x) (g k x) ∂μ) l (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖f k x - g k x‖ ^ p.val ∂μ) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := hEnergyBound
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Filter.Eventually.of_forall fun k =>
      hc.trans_le (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  · intro c hc
    let ε : ℝ := c / (2 * (|B| + 1))
    have hε : 0 < ε := div_pos hc (by positivity)
    obtain ⟨C, _, hmod⟩ :=
      PParabolic.Analysis.Internal.exists_integrated_euclidean_midpoint_modulus (n := n) p ε hε
    have hsmall : ε * B < c / 2 := by
      have hden : 0 < 2 * (|B| + 1) := by positivity
      have hfrac : B / (2 * (|B| + 1)) < 1 / 2 := by
        apply (div_lt_iff₀ hden).2
        linarith only [le_abs_self B]
      calc
        ε * B = c * (B / (2 * (|B| + 1))) := by dsimp [ε]; ring
        _ < c * (1 / 2) := mul_lt_mul_of_pos_left hfrac hc
        _ = c / 2 := by ring
    have hscaled : Tendsto (fun k =>
        C * ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f k x) (g k x) ∂μ) l (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hDefect
    filter_upwards [hscaled.eventually_lt_const (half_pos hc)] with k hk
    have hestimate := hmod μ (f k) (g k) (hf k) (hg k)
    have hb := mul_le_mul_of_nonneg_left (hB k) hε.le
    exact hestimate.trans_lt (by linarith only [hk, hb, hsmall])

end Wiener
