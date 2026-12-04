/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! One fixed transition profile, with a derivative bound chosen before radii. -/

public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Wiener.LocalEnergy.Moser

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [heq.deriv_eq, deriv_const]

private theorem deriv_smoothTransition_eq_zero_of_lt_zero {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [heq.deriv_eq, deriv_const]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ K := by
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    constructor
    · by_contra h
      exact hx (Wiener.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_lt_zero (lt_of_not_ge h))
    · by_contra h
      exact hx (PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_one_lt (lt_of_not_ge h))
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by norm_num)
  obtain ⟨K, hK⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨K, (norm_nonneg (deriv Real.smoothTransition 0)).trans (hK (mem_range_self 0)),
    fun x => by simpa only [Real.norm_eq_abs] using hK (mem_range_self x)⟩

end Wiener.LocalEnergy.Moser
