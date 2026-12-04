/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.LowDistribution
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
/-- Capping an actual nonnegative L1 slice preserves its actual mass bound. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.capped_slice_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ) (hi : Integrable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (k : ℝ) (hk : 0 ≤ k) (M : ℝ) (hm : (∫ x, w x ∂μ) ≤ M) :
    Integrable (fun x => min (w x) k) μ ∧
    (∫⁻ x, ‖min (w x) k‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
  have hsm : AEStronglyMeasurable (fun x => min (w x) k) μ :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hc : ∀ᵐ x ∂μ, ‖min (w x) k‖ ≤ ‖w x‖ := by
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx hk),Real.norm_eq_abs,abs_of_nonneg hx]
    exact min_le_left _ _
  have hci : Integrable (fun x => min (w x) k) μ := hi.norm.mono' hsm hc
  refine ⟨hci,?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm hci]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ x, ‖min (w x) k‖ ∂μ) = ∫ x, min (w x) k ∂μ := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    exact Real.norm_of_nonneg (le_min hx hk)
  rw [he]
  exact (integral_mono_ae hci hi (Filter.Eventually.of_forall fun x => min_le_left (w x) k)).trans hm
end Wiener.Necessity
