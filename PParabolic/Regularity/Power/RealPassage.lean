/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Passage
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Finite nonnegative extended energy estimates recover literal real
integrals and the real essential supremum, with integrability proved. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Power

/-- This is only the number-system passage: an extended estimate with finite
RHS gives genuine integrability and the corresponding real estimate. It does
not assert that a weak subsolution satisfies the supplied extended estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.real_energy_bound_of_extended {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} [NeZero μ] {ν : Measure β} {σ : Measure γ}
    {f : α → β → ℝ} {g r : γ → ℝ} {K : ℝ}
    (hf : ∀ᵐ t ∂μ, AEStronglyMeasurable (f t) ν ∧ 0 ≤ᵐ[ν] f t)
    (hg : AEStronglyMeasurable g σ) (hg0 : 0 ≤ᵐ[σ] g)
    (hr : AEStronglyMeasurable r σ) (hr0 : 0 ≤ᵐ[σ] r) (hK : 0 ≤ K)
    (hrfin : (∫⁻ y, ENNReal.ofReal (r y) ∂σ) ≠ ⊤)
    (h : essSup (fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν) μ +
        (∫⁻ y, ENNReal.ofReal (g y) ∂σ) ≤
      ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (r y) ∂σ) :
    (∀ᵐ t ∂μ, Integrable (f t) ν) ∧ Integrable g σ ∧ Integrable r σ ∧
      essSup (fun t => ∫ x, f t x ∂ν) μ + (∫ y, g y ∂σ) ≤ K * ∫ y, r y ∂σ := by
  let S : ℝ≥0∞ := essSup (fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν) μ
  have hBfin : ENNReal.ofReal K * (∫⁻ y, ENNReal.ofReal (r y) ∂σ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrfin
  have hsumfin : S + (∫⁻ y, ENNReal.ofReal (g y) ∂σ) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin h
  have hSfin : S ≠ ⊤ := (ENNReal.add_ne_top.mp hsumfin).1
  have hgfin : (∫⁻ y, ENNReal.ofReal (g y) ∂σ) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hsumfin).2
  have hgi : Integrable g σ := (lintegral_ofReal_ne_top_iff_integrable hg hg0).mp hgfin
  have hri : Integrable r σ := (lintegral_ofReal_ne_top_iff_integrable hr hr0).mp hrfin
  have hslice := ENNReal.ae_le_essSup (μ := μ)
    (fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν)
  have hfi : ∀ᵐ t ∂μ, Integrable (f t) ν := by
    filter_upwards [hf, hslice] with t hft hst
    exact (lintegral_ofReal_ne_top_iff_integrable hft.1 hft.2).mp
      (ne_top_of_le_ne_top hSfin hst)
  have hFeq : (fun t => ENNReal.ofReal (∫ x, f t x ∂ν)) =ᵐ[μ]
      fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν := by
    filter_upwards [hf, hfi] with t hft hfit
    exact ofReal_integral_eq_lintegral_ofReal hfit hft.2
  have hE0 : ∀ᵐ t ∂μ, 0 ≤ ∫ x, f t x ∂ν := by
    filter_upwards [hf] with t ht
    exact integral_nonneg_of_ae ht.2
  have hEupper : ∀ᵐ t ∂μ, (∫ x, f t x ∂ν) ≤ S.toReal := by
    filter_upwards [hFeq, hslice] with t heq ht
    exact (ENNReal.ofReal_le_iff_le_toReal hSfin).mp (heq.trans_le ht)
  have hupper : IsBoundedUnder (· ≤ ·) (ae μ) (fun t => ∫ x, f t x ∂ν) :=
    ⟨S.toReal, hEupper⟩
  have hlower : IsCoboundedUnder (· ≤ ·) (ae μ) (fun t => ∫ x, f t x ∂ν) :=
    isCoboundedUnder_le_of_eventually_le (ae μ) hE0
  have hSup : ENNReal.ofReal (essSup (fun t => ∫ x, f t x ∂ν) μ) = S :=
    (ENNReal.ofReal_essSup hlower hupper).trans (essSup_congr_ae hFeq)
  have hSup0 : 0 ≤ essSup (fun t => ∫ x, f t x ∂ν) μ := by
    obtain ⟨t, ht0, htSup⟩ := (hE0.and (ae_le_essSup hupper)).exists
    exact ht0.trans htSup
  have hG0 : 0 ≤ ∫ y, g y ∂σ := integral_nonneg_of_ae hg0
  have hR0 : 0 ≤ ∫ y, r y ∂σ := integral_nonneg_of_ae hr0
  refine ⟨hfi, hgi, hri, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hR0)).mp ?_⟩
  rw [ENNReal.ofReal_add hSup0 hG0, hSup,
    ofReal_integral_eq_lintegral_ofReal hgi hg0, ENNReal.ofReal_mul hK,
    ofReal_integral_eq_lintegral_ofReal hri hr0]
  exact h

end Wiener.LocalEnergy.Power
