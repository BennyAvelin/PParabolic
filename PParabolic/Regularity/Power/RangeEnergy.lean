/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RangeTruncation
public import PParabolic.Regularity.Power.PassageAe
public import PParabolic.Regularity.Power.Integrability
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Literal power energies pass through the actual smooth range exhaustion.
Only the AE sections furnished by raw source data are used. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- The supremum of the actual truncated nonnegative power densities is the
literal original power density, including cutoff and weight zero. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.iSup_ofReal_power_positiveApprox {p s w : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hw : 0 ≤ w) {delta : ℕ → ℝ} (hdpos : ∀ k, 0 < delta k)
    (hd : Tendsto delta atTop (𝓝 0)) :
    (⨆ k, ENNReal.ofReal (w * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s ^ p)) = ENNReal.ofReal (w * s ^ p) := by
  have ht := ((PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_positiveApprox hdpos hd hs).rpow_const (Or.inr hp)).const_mul w
  have ht' := ENNReal.tendsto_ofReal ht
  apply le_antisymm
  · refine iSup_le (fun k => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hs).1
      (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds (delta := delta k) hs).2 hp) hw
  · exact le_of_tendsto ht' (Eventually.of_forall (fun k => le_iSup
      (fun k => ENNReal.ofReal (w * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s ^ p)) k))

/-- Monotonicity of the exact nonnegative power density under decreasing
range thresholds. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.monotone_ofReal_power_positiveApprox {p s w : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hw : 0 ≤ w) {delta : ℕ → ℝ} (hdpos : ∀ k, 0 < delta k) (hd : Antitone delta) :
    Monotone (fun k => ENNReal.ofReal (w * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s ^ p)) := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hs).1
    (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_antitone_delta (hdpos j) (hd hij) hs) hp) hw

/-- Both literal power-energy terms pass through range exhaustion together.
The approximating inequalities and RHS limit are internal proof obligations
in the PDE consumer; no such estimate is a source-class premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_range_energy_passage {α β X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup X]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (p : PParabolic.Exponent) {eps : ℝ} {v phi : α × β → ℝ} {g : α × β → X}
    (hv : AEStronglyMeasurable v (μ.prod ν)) (hphi : AEStronglyMeasurable phi (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hv1 : ∀ᵐ y ∂μ.prod ν, 1 ≤ v y) (hphi0 : ∀ᵐ y ∂μ.prod ν, 0 ≤ phi y)
    {delta : ℕ → ℝ} (hdpos : ∀ k, 0 < delta k) (hdanti : Antitone delta)
    (hd : Tendsto delta atTop (𝓝 0)) {R : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hR : Tendsto R atTop (𝓝 B))
    (h : ∀ k,
      essSup (fun t => ∫⁻ x, ENNReal.ofReal
        (v (x,t) ^ (1+eps) * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) (phi (x,t)) ^ p.val) ∂μ) ν +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val *
          PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) (phi y) ^ p.val) ∂μ.prod ν) ≤ R k) :
    essSup (fun t => ∫⁻ x, ENNReal.ofReal
      (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val) ∂μ) ν +
      (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val) ∂μ.prod ν) ≤ B := by
  let f : ℕ → β → α → ℝ≥0∞ := fun k t x => ENNReal.ofReal
    (v (x,t) ^ (1+eps) * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) (phi (x,t)) ^ p.val)
  let z : ℕ → α × β → ℝ≥0∞ := fun k y => ENNReal.ofReal
    (v y ^ (eps-1) * ‖g y‖ ^ p.val * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) (phi y) ^ p.val)
  have hvE := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv hv1 (1+eps)
  have hvG := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv hv1 (eps-1)
  have hgm := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hg.norm
  have hcm (k : ℕ) := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
    ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one 0 (delta k)).continuous.comp_aestronglyMeasurable hphi)
  have hfm (k : ℕ) : ∀ᵐ t ∂ν, AEMeasurable (f k t) μ :=
    (hvE.mul (hcm k)).prodMk_right.mono (fun _ ht => ht.aemeasurable.ennreal_ofReal)
  have hzm (k : ℕ) : AEMeasurable (z k) (μ.prod ν) :=
    ((hvG.mul hgm).mul (hcm k)).aemeasurable.ennreal_ofReal
  have hmon : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Monotone (fun k => f k t x) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv1, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hphi0] with t hvt hpt
    filter_upwards [hvt, hpt] with x hvx hpx
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.monotone_ofReal_power_positiveApprox p.pos.le hpx
      (Real.rpow_nonneg (zero_le_one.trans hvx) _) hdpos hdanti
  have hzmon : ∀ᵐ y ∂μ.prod ν, Monotone (fun k => z k y) := by
    filter_upwards [hv1, hphi0] with y hvy hpy
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.monotone_ofReal_power_positiveApprox p.pos.le hpy
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvy) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) hdpos hdanti
  have hfEq : (fun t => ∫⁻ x, ⨆ k, f k t x ∂μ) =ᵐ[ν]
      fun t => ∫⁻ x, ENNReal.ofReal (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val) ∂μ := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv1, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hphi0] with t hvt hpt
    apply lintegral_congr_ae
    filter_upwards [hvt, hpt] with x hvx hpx
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.iSup_ofReal_power_positiveApprox p.pos.le hpx
      (Real.rpow_nonneg (zero_le_one.trans hvx) _) hdpos hd
  have hzEq : (fun y => ⨆ k, z k y) =ᵐ[μ.prod ν]
      fun y => ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val) := by
    filter_upwards [hv1, hphi0] with y hvy hpy
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.iSup_ofReal_power_positiveApprox p.pos.le hpy
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvy) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) hdpos hd
  have hpass := PParabolic.Regularity.Internal.LocalEnergy.Power.exhaustion_energy_le_of_tendsto_ae ν μ (μ.prod ν) f z hfm hmon hzm hzmon hR h
  rwa [essSup_congr_ae hfEq, lintegral_congr_ae hzEq] at hpass

end Wiener.LocalEnergy.Power
