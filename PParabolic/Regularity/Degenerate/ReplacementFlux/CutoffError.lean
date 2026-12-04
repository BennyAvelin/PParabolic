/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.IntegratedAbsorption
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory
namespace Wiener.Necessity

/-- The spatial-cutoff error is absolutely integrable from actual bounded
values, actual cutoff-gradient energy and a bounded time multiplier. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_shifted_power_cutoff_error {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent)
    {v a : α → ℝ} {d : α → E} (hv : AEStronglyMeasurable v μ)
    (hd : MemLp d p.q μ) {M : ℝ} (_hM : 0 ≤ M)
    (hvr : ∀ᵐ y ∂μ, 0 ≤ v y ∧ v y ≤ M)
    (ha : AEStronglyMeasurable a μ) {K : ℝ} (haK : ∀ᵐ y ∂μ, ‖a y‖ ≤ K)
    {beta eps : ℝ} (hbeta : 0 < beta) (heps : 0 < eps) :
    Integrable (fun y => a y*beta^(1-p.val)*(v y+eps)^(p.val-1+beta)*‖d y‖^p.val) μ := by
  have hi : Integrable (fun y => ‖d y‖^p.val) μ := by
    simpa only [p.q_toReal] using hd.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hr : 0 ≤ p.val-1+beta := by linarith [p.one_lt]
  have hpow := PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv (hvr.mono fun _ h => h.1) heps (p.val-1+beta)
  have hpbound : ∀ᵐ y ∂μ, ‖(v y+eps)^(p.val-1+beta)‖ ≤ (M+eps)^(p.val-1+beta) := by
    filter_upwards [hvr] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v y+eps) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hr
  have H := ((hi.bdd_mul hpow hpbound).const_mul (beta^(1-p.val))).bdd_mul ha haK
  convert H using 1
  ext y
  ring
end Wiener.Necessity
