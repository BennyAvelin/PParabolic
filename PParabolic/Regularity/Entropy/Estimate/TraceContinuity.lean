/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Strong L1 trace passage for weighted entropies on nonnegative states. -/

public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A strong L1 limit of nonnegative states is nonnegative. The filter may
encode only identified energy trace times; it is not restricted to a sequence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 {l : Filter ι} [NeBot l]
    {u : ι → X → ℝ} {u0 : X → ℝ} (hu0 : Integrable u0 μ)
    (hu : ∀ᶠ i in l, Integrable (u i) μ)
    (hnonneg : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (htrace : Tendsto (fun i => ∫ x, |u i x - u0 x| ∂μ) l (𝓝 0)) :
    ∀ᵐ x ∂μ, 0 ≤ u0 x := by
  have hneg : Integrable (fun x => max (-u0 x) 0) μ := hu0.neg.sup (integrable_zero X ℝ μ)
  have hle : ∫ x, max (-u0 x) 0 ∂μ ≤ 0 := by
    apply ge_of_tendsto htrace
    filter_upwards [hu, hnonneg] with i hi hni
    apply integral_mono_ae hneg (hi.sub hu0).abs
    filter_upwards [hni] with x hx
    change max (-u0 x) 0 ≤ |u i x - u0 x|
    apply max_le
    · exact by linarith only [hx, le_abs_self (u i x - u0 x)]
    · exact abs_nonneg _
  have heq : (fun x => max (-u0 x) 0) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hneg).mp
      (le_antisymm hle (integral_nonneg (fun x => le_max_right _ _)))
  filter_upwards [heq] with x hx
  have h := (le_max_left (-u0 x) 0).trans hx.le
  exact neg_nonpos.mp h

/-- Integrability follows from the actual half-line Lipschitz bound and J(0)=0;
no entropy integrability is an additional trace premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy {J : ℝ → ℝ} (hJ : Continuous J)
    (hJ0 : J 0 = 0)
    (hJL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |J a - J b| ≤ |a - b|)
    {q u : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1)
    (hu : Integrable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) :
    Integrable (fun x => q x * J (u x)) μ := by
  apply hu.norm.mono' (hq.mul (hJ.comp_aestronglyMeasurable hu.aestronglyMeasurable))
  filter_upwards [hq1, hu0] with x hx hux
  have hbound := hJL (u x) 0 hux le_rfl
  rw [hJ0, sub_zero, sub_zero] at hbound
  calc
    ‖q x * J (u x)‖ = |q x| * |J (u x)| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ 1 * |u x| := mul_le_mul hx hbound (abs_nonneg _) (by norm_num)
    _ = ‖u x‖ := by rw [one_mul, Real.norm_eq_abs]

/-- A bounded cutoff preserves the L1 Lipschitz constant of the actual entropy. -/
private theorem abs_integral_weighted_entropy_sub_le {J : ℝ → ℝ} (hJ : Continuous J)
    (hJ0 : J 0 = 0)
    (hJL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |J a - J b| ≤ |a - b|)
    {q u v : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x) :
    |(∫ x, q x * J (u x) ∂μ) - ∫ x, q x * J (v x) ∂μ| ≤
      ∫ x, |u x - v x| ∂μ := by
  rw [← integral_sub (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy hJ hJ0 hJL hq hq1 hu hu0)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy hJ hJ0 hJL hq hq1 hv hv0), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hu.sub hv).abs
  filter_upwards [hq1, hu0, hv0] with x hx hux hvx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  calc
    |q x| * |J (u x) - J (v x)| ≤ 1 * |u x - v x| :=
      mul_le_mul hx (hJL _ _ hux hvx) (abs_nonneg _) (by norm_num)
    _ = |u x - v x| := one_mul _

/-- Strong L1 bottom convergence passes through the literal entropy and cutoff.
Nonnegativity of the bottom trace is deduced from the supplied strong trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_weighted_entropy_of_L1 {l : Filter ι} [NeBot l]
    {J : ℝ → ℝ} (hJ : Continuous J) (hJ0 : J 0 = 0)
    (hJL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |J a - J b| ≤ |a - b|)
    {q : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1)
    {u : ι → X → ℝ} {u0 : X → ℝ} (hu0 : Integrable u0 μ)
    (hu : ∀ᶠ i in l, Integrable (u i) μ)
    (hnonneg : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (htrace : Tendsto (fun i => ∫ x, |u i x - u0 x| ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, q x * J (u i x) ∂μ) l
      (𝓝 (∫ x, q x * J (u0 x) ∂μ)) := by
  have hu00 := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 hu0 hu hnonneg htrace
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) ?_ htrace
  filter_upwards [hu, hnonneg] with i hi hni
  exact Wiener.LocalEnergy.Entropy.Estimate.abs_integral_weighted_entropy_sub_le hJ hJ0 hJL hq hq1 hi hu0 hni hu00

end Wiener.LocalEnergy.Entropy.Estimate
