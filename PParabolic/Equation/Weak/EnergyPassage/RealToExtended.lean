/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.EnergyPassage
end Wiener.LocalEnergy.Weak.EnergyPassage


/-! Conversion of a genuine finite real energy bound to the identical bound
with nonnegative extended integrals. This is a conditional number-system helper;
its source-facing consumer must derive all premises from the original PDE. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Weak.EnergyPassage

/-- Genuine nonnegative real slice/principal/RHS integrals and an actual slice
upper bound identify the extended energy estimate without changing its constant.
This theorem does not assert that any weak subsolution satisfies the real bound. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.EnergyPassage.extended_energy_bound_of_real {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} [NeZero μ] {ν : Measure β} {σ : Measure γ}
    {f : α → β → ℝ} {g r : γ → ℝ} {K B : ℝ}
    (hf : ∀ᵐ t ∂μ, Integrable (f t) ν ∧ 0 ≤ᵐ[ν] f t)
    (hEb : ∀ᵐ t ∂μ, (∫ x, f t x ∂ν) ≤ B)
    (hg : Integrable g σ) (hg0 : 0 ≤ᵐ[σ] g)
    (hr : Integrable r σ) (hr0 : 0 ≤ᵐ[σ] r) (hK : 0 ≤ K)
    (h : essSup (fun t => ∫ x, f t x ∂ν) μ + (∫ y, g y ∂σ) ≤ K * ∫ y, r y ∂σ) :
    essSup (fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν) μ +
        (∫⁻ y, ENNReal.ofReal (g y) ∂σ) ≤
      ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (r y) ∂σ := by
  have hE0 : ∀ᵐ t ∂μ, 0 ≤ ∫ x, f t x ∂ν :=
    hf.mono (fun _ ht => integral_nonneg_of_ae ht.2)
  have hupper : IsBoundedUnder (· ≤ ·) (ae μ) (fun t => ∫ x, f t x ∂ν) := ⟨B, hEb⟩
  have hlower : IsCoboundedUnder (· ≤ ·) (ae μ) (fun t => ∫ x, f t x ∂ν) :=
    isCoboundedUnder_le_of_eventually_le (ae μ) hE0
  have hFeq : (fun t => ENNReal.ofReal (∫ x, f t x ∂ν)) =ᵐ[μ]
      fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν :=
    hf.mono (fun _ ht => ofReal_integral_eq_lintegral_ofReal ht.1 ht.2)
  have hSup : ENNReal.ofReal (essSup (fun t => ∫ x, f t x ∂ν) μ) =
      essSup (fun t => ∫⁻ x, ENNReal.ofReal (f t x) ∂ν) μ :=
    (ENNReal.ofReal_essSup hlower hupper).trans (essSup_congr_ae hFeq)
  have hSup0 : 0 ≤ essSup (fun t => ∫ x, f t x ∂ν) μ := by
    obtain ⟨t, ht0, htSup⟩ := (hE0.and (ae_le_essSup hupper)).exists
    exact ht0.trans htSup
  have hG0 : 0 ≤ ∫ y, g y ∂σ := integral_nonneg_of_ae hg0
  have hext := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add hSup0 hG0, hSup,
    ofReal_integral_eq_lintegral_ofReal hg hg0,
    ENNReal.ofReal_mul hK, ofReal_integral_eq_lintegral_ofReal hr hr0] at hext
  exact hext

end Wiener.LocalEnergy.Weak.EnergyPassage
