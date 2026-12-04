/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Parabolic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener


/-! # Faithful real and extended-nonnegative Sobolev moments -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener

/-- On a nonnegative representative, the ENNReal Sobolev moment is the literal
nonnegative real power, with no conversion through `toReal`. -/
private theorem lintegral_enorm_rpow_eq_of_nonneg
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (s : ℝ) (hs : 0 ≤ s) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) = ∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hf] with x hx
  rw [Real.enorm_eq_ofReal hx, ENNReal.ofReal_rpow_of_nonneg hx hs]

/-- Finite real moments agree exactly with the ENNReal moments used by the
parabolic estimate. This equality preserves zero and avoids top-toReal loss. -/
private theorem lintegral_enorm_rpow_eq_ofReal_integral
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (s : ℝ) (hs : 0 ≤ s) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ s) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) = ENNReal.ofReal (∫ x, f x ^ s ∂μ) := by
  rw [lintegral_enorm_rpow_eq_of_nonneg μ f s hs hf]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (hf.mono fun x hx => Real.rpow_nonneg hx s)).symm

/-- The same exact conversion for the physical-gradient energy. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.lintegral_gradient_rpow_eq_ofReal_integral
    {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (g : α → E) (s : ℝ) (hs : 0 ≤ s)
    (hi : Integrable (fun x => ‖g x‖ ^ s) μ) :
    (∫⁻ x, ‖g x‖ₑ ^ s ∂μ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ s ∂μ) := by
  have heq (x : α) : ‖g x‖ₑ = ‖(‖g x‖ : ℝ)‖ₑ := by
    simp only [enorm_eq_nnnorm, nnnorm_norm]
  simp_rw [heq]
  exact Wiener.lintegral_enorm_rpow_eq_ofReal_integral μ (fun x => ‖g x‖) s hs
    (Filter.Eventually.of_forall fun x => norm_nonneg _) hi

end Wiener
