/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.BoundedPowers
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Real essential suprema are used with a nonzero measure and positive state
range; boundedness follows from the original data. -/

public section
noncomputable section

open Filter MeasureTheory

namespace Wiener.LocalEnergy.Moser.Iteration

/-- Both conditional-completeness bounds follow from the actual state range. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {f : X → ℝ} {H : ℝ} (hmu : mu ≠ 0)
    (hlo : ∀ᵐ x ∂mu, 1 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ H) :
    1 ≤ essSup f mu ∧ essSup f mu ≤ H ∧ ∀ᵐ x ∂mu, f x ≤ essSup f mu := by
  have : NeZero mu := ⟨hmu⟩
  have hsup : ∀ᵐ x ∂mu, f x ≤ essSup f mu :=
    ae_le_essSup (isBoundedUnder_of_eventually_le hhi)
  obtain ⟨x, h1, h2⟩ := (hlo.and hsup).exists
  exact ⟨h1.trans h2, PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_le_of_one_le_of_ae_le hmu hlo hhi, hsup⟩

/-- The real and extended essential-supremum bounds use the lower and upper
state bounds. -/
private theorem ofReal_real_essSup_of_bounded
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {f : X → ℝ} {H : ℝ} (hmu : mu ≠ 0)
    (hlo : ∀ᵐ x ∂mu, 1 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ H) :
    ENNReal.ofReal (essSup f mu) = essSup (fun x => ENNReal.ofReal (f x)) mu := by
  have : NeZero mu := ⟨hmu⟩
  exact ENNReal.ofReal_essSup (isCoboundedUnder_le_of_eventually_le (ae mu) hlo)
    (isBoundedUnder_of_eventually_le hhi)

/-- The literal source interpolation between two power integrals. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_power_le_essSup_mul
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {f : X → ℝ} {H q r : ℝ} (hmu : mu ≠ 0)
    (hmeas : AEStronglyMeasurable f mu)
    (hlo : ∀ᵐ x ∂mu, 1 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ H)
    (hr : 0 ≤ r) :
    (∫ x, (f x)^(q+r) ∂mu) ≤ (essSup f mu)^r*(∫ x, (f x)^q ∂mu) := by
  have hs := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded hmu hlo hhi
  have hmain : (∫ x, (f x)^(q+r) ∂mu) ≤
      ∫ x, (essSup f mu)^r*(f x)^q ∂mu := by
    apply integral_mono_ae (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded hmeas hlo hhi)
      ((PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded hmeas hlo hhi).const_mul _)
    filter_upwards [hlo, hs.2.2] with x hxlo hxhi
    rw [Real.rpow_add (zero_lt_one.trans_le hxlo)]
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hxlo) hxhi hr)
      (Real.rpow_nonneg (zero_le_one.trans hxlo) q)
    simpa only [mul_comm] using h
  simpa only [integral_const_mul] using hmain

end Wiener.LocalEnergy.Moser.Iteration
