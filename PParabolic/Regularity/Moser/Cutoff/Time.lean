/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Transition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Smooth lower-time cutoffs that do not vanish at the upper time. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a + b) / 2) / (b - (a + b) / 2))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (a b : ℝ) : ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (a b t : ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ (a + b) / 2) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by linarith : 0 < b - (a + b) / 2)).mpr
  linarith only [ht]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_bottomCutoff (a b t : ℝ) :
    deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t =
      deriv Real.smoothTransition ((t - (a + b) / 2) / (b - (a + b) / 2)) /
        (b - (a + b) / 2) := by
  have hs : HasDerivAt (fun t : ℝ => (t - (a + b) / 2) / (b - (a + b) / 2))
      (1 / (b - (a + b) / 2)) t :=
    ((hasDerivAt_id t).sub_const _).div_const _
  have hT : DifferentiableAt ℝ Real.smoothTransition
      ((t - (a + b) / 2) / (b - (a + b) / 2)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by norm_num) _
  change deriv (fun t => Real.smoothTransition
    ((t - (a + b) / 2) / (b - (a + b) / 2))) t = _
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
    (hT.hasDerivAt.comp t hs).deriv

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le {K a b : ℝ} (hab : a < b)
    (hK : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ K) (t : ℝ) :
    |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t| ≤ 2 * K / (b - a) := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_bottomCutoff, abs_div, abs_of_pos (by linarith : 0 < b - (a + b) / 2)]
  calc
    _ ≤ K / (b - (a + b) / 2) :=
      div_le_div_of_nonneg_right (hK _) (by linarith)
    _ = 2 * K / (b - a) := by
      rw [show b - (a + b) / 2 = (b - a) / 2 by ring]
      field_simp

end Wiener.LocalEnergy.Moser
