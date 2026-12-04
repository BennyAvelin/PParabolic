/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RangeRhs
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Finiteness and separate integrability of the literal cutoff error terms. -/

public section
noncomputable section

open MeasureTheory Filter

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- The two nonnegative error terms are genuinely integrable separately when
their literal combined RHS is finite. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_weighted_cutoff_errors {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {w dt : α → ℝ} {d : α → E}
    (hw : AEStronglyMeasurable w μ) (hd : AEStronglyMeasurable d μ)
    (hdt : AEStronglyMeasurable dt μ) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    (hR : Integrable (fun y => w y * (‖d y‖ ^ p.val + |dt y|)) μ) :
    Integrable (fun y => w y * ‖d y‖ ^ p.val) μ ∧
      Integrable (fun y => w y * |dt y|) μ := by
  have hdp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hd.norm
  constructor
  · apply hR.mono' (hw.mul hdp)
    filter_upwards [hw0] with y hy
    change ‖w y * ‖d y‖ ^ p.val‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hy
  · apply hR.mono' (hw.mul hdt.norm)
    filter_upwards [hw0] with y hy
    change ‖w y * |dt y|‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hy (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) hy

/-- Each actual range-truncated RHS is integrable, and its density is
dominated by the original one. This derives the finite branch for every
approximating cutoff without adding an integrability premise to the source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_rhs_range {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (p : PParabolic.Exponent)
    {w phi dt : α → ℝ} {d : α → E} (delta : ℝ)
    (hw : AEStronglyMeasurable w μ) (hphi : AEStronglyMeasurable phi μ)
    (hd : AEStronglyMeasurable d μ) (hdt : AEStronglyMeasurable dt μ)
    (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    (hR : Integrable (fun y => w y * (‖d y‖ ^ p.val + |dt y|)) μ) :
    Integrable (fun y => w y * (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • d y‖ ^ p.val +
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * dt y|)) μ ∧
    (∀ᵐ y ∂μ, w y * (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • d y‖ ^ p.val +
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * dt y|) ≤ w y * (‖d y‖ ^ p.val + |dt y|)) := by
  have hs := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 delta).comp_aestronglyMeasurable hphi
  have hm := hw.mul (((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
    (hs.smul hd).norm).add (hs.mul hdt).norm)
  have hbound : ∀ᵐ y ∂μ, ‖w y * (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • d y‖ ^ p.val +
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * dt y|)‖ ≤ w y * (‖d y‖ ^ p.val + |dt y|) := by
    filter_upwards [hw0] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg hy (add_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))]
    apply mul_le_mul_of_nonneg_left _ hy
    apply add_le_add
    · exact Real.rpow_le_rpow (norm_nonneg _)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le delta (phi y) (d y)) p.pos.le
    · simpa only [smul_eq_mul, Real.norm_eq_abs] using
        PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le delta (phi y) (dt y)
  refine ⟨hR.mono' hm hbound, ?_⟩
  filter_upwards [hbound] with y hy
  exact (le_abs_self _).trans hy

end Wiener.LocalEnergy.Power
