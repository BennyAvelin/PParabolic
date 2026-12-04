/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Passage
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Exhaustion with the AE section measurability supplied by actual raw source
data. No all-time representative or all-time section regularity is assumed. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Power

/-- The AE-time version of the spatial MCT/essential-supremum interchange. -/
private theorem essSup_lintegral_iSup_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : ℕ → α → β → ℝ≥0∞)
    (hf : ∀ k, ∀ᵐ t ∂μ, AEMeasurable (f k t) ν)
    (hm : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, Monotone (fun k => f k t x)) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ =
      ⨆ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ := by
  have heq : (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) =ᵐ[μ]
      fun t => ⨆ k, ∫⁻ x, f k t x ∂ν := by
    filter_upwards [ae_all_iff.mpr hf, hm] with t ht hmt
    exact lintegral_iSup' ht hmt
  rw [essSup_congr_ae heq, PParabolic.Regularity.Internal.LocalEnergy.Power.essSup_iSup]

/-- Full exhaustion passage with only AE source sections and AE monotonicity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exhaustion_energy_eq_iSup_ae {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (σ : Measure γ)
    (f : ℕ → α → β → ℝ≥0∞) (g : ℕ → γ → ℝ≥0∞)
    (hf : ∀ k, ∀ᵐ t ∂μ, AEMeasurable (f k t) ν)
    (hfm : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, Monotone (fun k => f k t x))
    (hg : ∀ k, AEMeasurable (g k) σ) (hgm : ∀ᵐ y ∂σ, Monotone (fun k => g k y)) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ + (∫⁻ y, ⨆ k, g k y ∂σ) =
      ⨆ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ + ∫⁻ y, g k y ∂σ := by
  rw [Wiener.LocalEnergy.Power.essSup_lintegral_iSup_ae μ ν f hf hfm, lintegral_iSup' hg hgm]
  apply ENNReal.iSup_add_iSup_of_monotone
  · intro i j hij
    exact essSup_mono_ae (hfm.mono (fun _ ht =>
      lintegral_mono_ae (ht.mono (fun _ hx => hx hij))))
  · intro i j hij
    exact lintegral_mono_ae (hgm.mono (fun _ hy => hy hij))

/-- The actual source AE sections suffice for passing the two energy terms
through a cutoff exhaustion whose literal RHS converges. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exhaustion_energy_le_of_tendsto_ae {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (σ : Measure γ)
    (f : ℕ → α → β → ℝ≥0∞) (g : ℕ → γ → ℝ≥0∞)
    (hf : ∀ k, ∀ᵐ t ∂μ, AEMeasurable (f k t) ν)
    (hfm : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, Monotone (fun k => f k t x))
    (hg : ∀ k, AEMeasurable (g k) σ) (hgm : ∀ᵐ y ∂σ, Monotone (fun k => g k y))
    {R : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hR : Tendsto R atTop (𝓝 B))
    (h : ∀ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ + ∫⁻ y, g k y ∂σ ≤ R k) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ + (∫⁻ y, ⨆ k, g k y ∂σ) ≤ B := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Power.exhaustion_energy_eq_iSup_ae μ ν σ f g hf hfm hg hgm]
  refine iSup_le (fun k => ge_of_tendsto hR ?_)
  filter_upwards [eventually_ge_atTop k] with j hkj
  refine le_trans (add_le_add ?_ ?_) (h j)
  · exact essSup_mono_ae (hfm.mono (fun _ ht =>
      lintegral_mono_ae (ht.mono (fun _ hx => hx hkj))))
  · exact lintegral_mono_ae (hgm.mono (fun _ hy => hy hkj))

end Wiener.LocalEnergy.Power
