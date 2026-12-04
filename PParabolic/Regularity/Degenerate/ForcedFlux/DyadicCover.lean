/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.LevelBand
public import Mathlib.Algebra.Order.Archimedean.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Function
namespace Wiener.Necessity
/-- The actual dyadic strict/closed bands cover every positive raw value. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_dyadic_band_cover {α : Type*} (w : α → ℝ) (k0 : ℝ) (hk0 : 0 < k0) :
    {y | 0 < w y} = ⋃ j : ℤ, {y | k0*(2:ℝ)^j < w y ∧ w y ≤ 2*(k0*(2:ℝ)^j)} := by
  ext y
  constructor
  · intro hy
    obtain ⟨j,hj⟩ := exists_mem_Ioc_zpow (div_pos hy hk0) (by norm_num : (1:ℝ)<2)
    apply mem_iUnion.mpr
    refine ⟨j,?_,?_⟩
    · have hh := (lt_div_iff₀ hk0).mp hj.1
      simpa only [mul_comm] using hh
    · have hh := (div_le_iff₀ hk0).mp hj.2
      rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one] at hh
      nlinarith
  · intro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact (mul_pos hk0 (zpow_pos (by norm_num : (0:ℝ)<2) j)).trans hj.1
/-- Distinct dyadic strict/closed bands are genuinely disjoint. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_dyadic_bands_disjoint {α : Type*} (w : α → ℝ) (k0 : ℝ) (hk0 : 0 < k0) :
    Pairwise (Disjoint on (fun j : ℤ => {y | k0*(2:ℝ)^j < w y ∧ w y ≤ 2*(k0*(2:ℝ)^j)})) := by
  have hsep : ∀ i j : ℤ, i < j → 2*(k0*(2:ℝ)^i) ≤ k0*(2:ℝ)^j := by
    intro i j hij
    have hh := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2)
      (show i+1 ≤ j by omega)) hk0.le
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one] at hh
    nlinarith
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.2.trans (hsep i j h))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (hsep j i h))) hi.1
end Wiener.Necessity
