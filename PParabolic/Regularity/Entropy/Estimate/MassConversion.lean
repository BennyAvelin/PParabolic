/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.TraceContinuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Conversion of the literal entropy comparison into inner-ball physical mass. -/

public section
noncomputable section
open MeasureTheory Set Filter

namespace Wiener.LocalEnergy.Entropy.Estimate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The only additive loss is a fixed spatial-volume term. The lower entropy
comparison is used on the plateau, while entropy nonnegativity controls its
complement. This lemma makes no PDE or entropy-evolution assertion. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_on_plateau_le_entropy {J : ℝ → ℝ} (hJ : Continuous J)
    (hJ0 : J 0 = 0)
    (hJL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |J a - J b| ≤ |a - b|)
    (hJn : ∀ a : ℝ, 0 ≤ a → 0 ≤ J a)
    {C : ℝ} (hlinear : ∀ a : ℝ, 0 ≤ a → a / 2 - C ≤ J a)
    {q u : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq01 : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1)
    (hu : Integrable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    {A : Set X} (hA : MeasurableSet A) (hplateau : ∀ x ∈ A, q x = 1) :
    (∫ x in A, u x ∂μ) ≤
      2 * (∫ x, q x * J (u x) ∂μ) + 2 * C * μ.real A := by
  have hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1 := by
    filter_upwards [hq01] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hqu := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy hJ hJ0 hJL hq hq1 hu hu0
  have hj : Integrable (fun x => J (u x)) μ := by
    simpa only [one_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy hJ hJ0 hJL
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (1 : ℝ)) μ)
        (ae_of_all μ (fun _ => by norm_num)) hu hu0
  have hcomp : (∫ x in A, u x ∂μ) ≤
      ∫ x in A, 2 * (J (u x) + C) ∂μ := by
    apply integral_mono_ae hu.restrict ((hj.restrict.add (integrable_const C)).const_mul 2)
    filter_upwards [ae_restrict_of_ae hu0] with x hx
    have h := hlinear (u x) hx
    change u x ≤ 2 * (J (u x) + C)
    linarith only [h]
  have hplateau_int : (∫ x in A, J (u x) ∂μ) =
      ∫ x in A, q x * J (u x) ∂μ := by
    apply setIntegral_congr_fun hA
    intro x hx
    change J (u x) = q x * J (u x)
    rw [hplateau x hx, one_mul]
  have hnonneg : 0 ≤ᵐ[μ] (fun x => q x * J (u x)) := by
    filter_upwards [hq01, hu0] with x hx hux
    exact mul_nonneg hx.1 (hJn _ hux)
  have hsub := setIntegral_le_integral (s := A) hqu hnonneg
  rw [integral_const_mul, integral_add hj.restrict (integrable_const C),
    setIntegral_const, smul_eq_mul, hplateau_int] at hcomp
  linarith only [hcomp, hsub]

omit [IsFiniteMeasure μ] in
/-- The upper entropy comparison controls the actual initial entropy by the
initial L1 mass, with the same cutoff and without a height-dependent constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_weighted_entropy_le_mass {J : ℝ → ℝ} (hJ : Continuous J)
    (hJ0 : J 0 = 0)
    (hJL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |J a - J b| ≤ |a - b|)
    (hJn : ∀ a : ℝ, 0 ≤ a → 0 ≤ J a)
    (hupper : ∀ a : ℝ, 0 ≤ a → J a ≤ a)
    {q u : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq01 : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1)
    (hu : Integrable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) :
    (∫ x, q x * J (u x) ∂μ) ≤ ∫ x, u x ∂μ := by
  have hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1 := by
    filter_upwards [hq01] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  apply integral_mono_ae (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy hJ hJ0 hJL hq hq1 hu hu0) hu
  filter_upwards [hq01, hu0] with x hx hux
  exact (mul_le_of_le_one_left (hJn _ hux) hx.2).trans (hupper _ hux)

end Wiener.LocalEnergy.Entropy.Estimate
