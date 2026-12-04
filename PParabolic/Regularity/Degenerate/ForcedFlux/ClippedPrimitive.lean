/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.PositivePartEnergy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity

/-- The actual clipped H primitive is nonnegative, even before using the
source nonnegativity. Its value at the zero initial difference is zero. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : Lp ℝ 2 μ) (hc : ∀ᵐ x ∂μ, 0 ≤ c x) (u : Lp ℝ 2 μ) :
    0 ≤ (1/2:ℝ)*‖u‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy u c := by
  have hb : ‖Lp.posPart (u-c)‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_posPart (u-c),Lp.coeFn_sub u c,hc] with x hx hsub hcx
    rw [hx,hsub,Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le ((sub_le_self _ hcx).trans (le_abs_self _)) (abs_nonneg _)
  change 0 ≤ (1/2:ℝ)*‖u‖^2-(1/2:ℝ)*‖Lp.posPart (u-c)‖^2
  nlinarith only [hb,norm_nonneg u,norm_nonneg (Lp.posPart (u-c))]

theorem _root_.PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : Lp ℝ 2 μ) (hc : ∀ᵐ x ∂μ, 0 ≤ c x) :
    (1/2:ℝ)*‖(0 : Lp ℝ 2 μ)‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy 0 c = 0 := by
  have hh := PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_nonneg μ c hc 0
  have hn : 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy (0 : Lp ℝ 2 μ) c := by
    change 0 ≤ (1/2:ℝ)*‖Lp.posPart (0-c)‖^2
    positivity
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub] at hh ⊢
  exact neg_eq_zero.mpr (le_antisymm (by linarith only [hh]) hn)
end Wiener.Necessity
