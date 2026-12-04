/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Local Wiener proof of the integrated Euclidean midpoint criterion. -/
module

public import PParabolic.Analysis.EuclideanMidpointIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener


/-! Conditional strong Cauchy criteria in the actual Euclidean vector `Lᵖ`
space. The hypotheses are a uniform integrated energy bound and vanishing
integrated literal midpoint defects; no minimizing sequence is constructed. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- The `p`th power of the distance between canonical vector `Lᵖ` classes is
exactly the integral of the Euclidean norm power of their difference. -/
theorem _root_.PParabolic.Analysis.Internal.euclidean_lp_distance_rpow_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {f g : α → PParabolic.HilbertVec n}
    (hf : MemLp f p.q μ) (hg : MemLp g p.q μ) :
    dist (hf.toLp f) (hg.toLp g) ^ p.val =
      ∫ x, ‖f x - g x‖ ^ p.val ∂μ := by
  have hq0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hqtop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp,
    toReal_eLpNorm (hf.sub hg).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop (hf.sub hg).aestronglyMeasurable,
    p.q_toReal]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) p.pos.ne'

/-- Uniform integrated Euclidean energy bounds and vanishing two-parameter
midpoint defects make the canonical vector `Lᵖ` classes Cauchy. -/
private theorem cauchySeq_toLp_of_euclidean_midpoint_defect_tendsto_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (f : ℕ → α → PParabolic.HilbertVec n)
    (hf : ∀ k, MemLp (f k) p.q μ)
    (hEnergyBound : ∃ B : ℝ, ∀ k, ∫ x, ‖f k x‖ ^ p.val ∂μ ≤ B)
    (hDefect : Tendsto (fun kl : ℕ × ℕ =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f kl.1 x) (f kl.2 x) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0)) :
    CauchySeq (fun k => (hf k).toLp (f k)) := by
  have hpairBound : ∃ B : ℝ, ∀ kl : ℕ × ℕ,
      (∫ x, ‖f kl.1 x‖ ^ p.val ∂μ) + ∫ x, ‖f kl.2 x‖ ^ p.val ∂μ ≤ B := by
    obtain ⟨B, hB⟩ := hEnergyBound
    exact ⟨B + B, fun kl => add_le_add (hB kl.1) (hB kl.2)⟩
  have hdifference := PParabolic.Analysis.Internal.integrated_euclidean_difference_tendsto_zero p
    (atTop ×ˢ atTop) (fun kl : ℕ × ℕ => f kl.1) (fun kl => f kl.2)
    (fun kl => hf kl.1) (fun kl => hf kl.2) hpairBound hDefect
  apply Metric.cauchySeq_iff.2
  intro ε hε
  have hsmall := hdifference.eventually_lt_const (Real.rpow_pos_of_pos hε p.val)
  have hdistSmall : ∀ᶠ kl : ℕ × ℕ in (atTop ×ˢ atTop),
      dist ((hf kl.1).toLp (f kl.1)) ((hf kl.2).toLp (f kl.2)) < ε := by
    filter_upwards [hsmall] with kl hkl
    rw [← PParabolic.Analysis.Internal.euclidean_lp_distance_rpow_eq_integral p (hf kl.1) (hf kl.2)] at hkl
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le p.pos).mp hkl
  have hdistAtTop : ∀ᶠ kl : ℕ × ℕ in atTop,
      dist ((hf kl.1).toLp (f kl.1)) ((hf kl.2).toLp (f kl.2)) < ε := by
    simpa only [Filter.prod_atTop_atTop_eq] using hdistSmall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self.mp hdistAtTop
  exact ⟨N, fun k hk l hl => hN k l hk hl⟩

/-- The same criterion directly for sequences of genuine Euclidean vector
`Lᵖ` elements, using their canonical measurable representatives. -/
theorem _root_.PParabolic.Analysis.Internal.cauchySeq_lp_of_euclidean_midpoint_defect_tendsto_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (hEnergyBound : ∃ B : ℝ, ∀ k, ∫ x, ‖u k x‖ ^ p.val ∂μ ≤ B)
    (hDefect : Tendsto (fun kl : ℕ × ℕ =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (u kl.1 x) (u kl.2 x) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0)) :
    CauchySeq u := by
  have h := Wiener.cauchySeq_toLp_of_euclidean_midpoint_defect_tendsto_zero p
    (fun k x => u k x) (fun k => Lp.memLp (u k)) hEnergyBound hDefect
  simpa only [Lp.toLp_coeFn] using h

end Wiener
