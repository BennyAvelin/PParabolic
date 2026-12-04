/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Integrability
public import PParabolic.Equation.Weak.Basic.Profiles
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Literal slice-energy regularity from the raw bounded source state. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Power

/-- The bounded source gives genuine product/slice integrability, measurable
slice energy, nonnegativity and an actual essential bound. The height enters
these integrability facts only, not the Caccioppoli constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_energy_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : PParabolic.Exponent) {v phi : α × β → ℝ} {eps M : ℝ}
    (hv : AEStronglyMeasurable v (μ.prod ν))
    (hphi : AEStronglyMeasurable phi (μ.prod ν))
    (hrange : ∀ᵐ y ∂μ.prod ν, 1 ≤ v y ∧ v y ≤ M)
    (hphi01 : ∀ᵐ y ∂μ.prod ν, 0 ≤ phi y ∧ phi y ≤ 1) :
    Integrable (fun y => v y ^ (1 + eps) * phi y ^ p.val) (μ.prod ν) ∧
    Integrable (fun t => ∫ x, v (x,t) ^ (1 + eps) * phi (x,t) ^ p.val ∂μ) ν ∧
    ∀ᵐ t ∂ν,
      0 ≤ (∫ x, v (x,t) ^ (1 + eps) * phi (x,t) ^ p.val ∂μ) ∧
      ‖∫ x, v (x,t) ^ (1 + eps) * phi (x,t) ^ p.val ∂μ‖ ≤
        max 1 (M ^ (1 + eps)) * μ.real Set.univ := by
  have hvpow := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv (hrange.mono (fun _ h => h.1)) (1+eps)
  have hphipow := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hphi
  have hbound : ∀ᵐ y ∂μ.prod ν,
      ‖v y ^ (1 + eps) * phi y ^ p.val‖ ≤ max 1 (M ^ (1 + eps)) := by
    filter_upwards [hrange, hphi01] with y hvy hphiy
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hphiy.1 _)]
    calc
      _ ≤ max 1 (M ^ (1 + eps)) * 1 := mul_le_mul
        (PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hvy.1 hvy.2)
        (Real.rpow_le_one hphiy.1 hphiy.2 p.pos.le)
        (Real.rpow_nonneg hphiy.1 _) ((zero_le_one.trans (le_max_left _ _)))
      _ = _ := mul_one _
  have hi : Integrable (fun y => v y ^ (1 + eps) * phi y ^ p.val) (μ.prod ν) :=
    (memLp_one_iff_integrable).mp (MemLp.of_bound (hvpow.mul hphipow)
      (max 1 (M ^ (1+eps))) hbound)
  refine ⟨hi, hi.integral_prod_right, ?_⟩
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrange, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hphi01,
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound] with t hvt hpt hbt
  refine ⟨integral_nonneg_of_ae ?_, norm_integral_le_of_norm_le_const hbt⟩
  filter_upwards [hvt, hpt] with x hvx hpx
  exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvx.1) _)
    (Real.rpow_nonneg hpx.1 _)

end Wiener.LocalEnergy.Power
