/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapDistribution
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
/-- Actual bounded caps on the original finite cylinder have genuine higher
moments, before any real moment or distribution inequality is used. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_capped_norm_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (w : α → ℝ)
    (hw : AEStronglyMeasurable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (k q : ℝ) (hk : 0 ≤ k) (hq : 0 ≤ q) :
    Integrable (fun x => |min (w x) k|^q) μ := by
  have hc : Continuous (fun r : ℝ => |min r k|^q) :=
    ((continuous_id.min continuous_const).abs).rpow_const (fun _ => Or.inr hq)
  apply (integrable_const (k^q)).mono' (hc.comp_aestronglyMeasurable hw)
  filter_upwards [hn] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (le_min hx hk)]
  exact Real.rpow_le_rpow (le_min hx hk) (min_le_right _ _) hq
end Wiener.Necessity
