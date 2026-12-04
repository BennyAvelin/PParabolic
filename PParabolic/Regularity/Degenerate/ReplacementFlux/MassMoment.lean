/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity

/-- Actual L1 membership and an actual nonnegative height bound give the
source power-moment estimate, with integrability derived and zeros handled. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_power_le_mass_times_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {v : α → ℝ} (hi : Integrable v μ)
    {H S r : ℝ} (hH : 0 ≤ H) (hr : 1 < r)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ H) (hm : (∫ x, v x ∂μ) ≤ S) :
    Integrable (fun x => (v x)^r) μ ∧ (∫ x, (v x)^r ∂μ) ≤ H^(r-1)*S := by
  have hpos : 0 < r-1 := sub_pos.mpr hr
  have he : ∀ᵐ x ∂μ, (v x)^r = (v x)^(r-1)*v x := by
    filter_upwards [hv] with x hx
    by_cases hz : v x = 0
    · rw [hz,Real.zero_rpow (by linarith : r ≠ 0),Real.zero_rpow hpos.ne',mul_zero]
    · have hxpos : 0 < v x := lt_of_le_of_ne hx.1 (Ne.symm hz)
      calc
        (v x)^r = (v x)^((r-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hxpos,Real.rpow_one]
  have hpm := (Real.continuous_rpow_const hpos.le).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hpb : ∀ᵐ x ∂μ, ‖(v x)^(r-1)‖ ≤ H^(r-1) := by
    filter_upwards [hv] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_rpow hx.1 hx.2 hpos.le
  have hp : Integrable (fun x => (v x)^r) μ := (hi.bdd_mul hpm hpb).congr (he.mono fun _ h => h.symm)
  have hle : ∀ᵐ x ∂μ, (v x)^r ≤ H^(r-1)*v x := by
    filter_upwards [hv,he] with x hx hex
    rw [hex]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 hpos.le) hx.1
  refine ⟨hp,?_⟩
  calc
    _ ≤ ∫ x, H^(r-1)*v x ∂μ := integral_mono_ae hp (hi.const_mul _) hle
    _ = H^(r-1)*(∫ x, v x ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hH _)
end Wiener.Necessity
