/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity

/-- The exact source convexity factor for the ORIGINAL two gradients. -/
private theorem norm_power_flux_recombination {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Gu Gv : PParabolic.HilbertVec n) :
    ‖Gu‖^(p.val-1) ≤ (2:ℝ)^(p.val-2)*(‖Gv‖^(p.val-1)+‖Gu-Gv‖^(p.val-1)) := by
  have hnorm : ‖Gu‖ ≤ ‖Gv‖+‖Gu-Gv‖ := by
    have H := norm_add_le Gv (Gu-Gv)
    simpa only [add_sub_cancel] using H
  apply (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans
  have H := NNReal.rpow_add_le_mul_rpow_add_rpow ‖Gv‖₊ ‖Gu-Gv‖₊ (p := p.val-1) (by linarith)
  have he : p.val-1-1=p.val-2 := by ring
  rw [he] at H
  exact_mod_cast H

/-- Actual flux memberships give the source recombination integral, with
original-flux membership derived by domination rather than assumed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_flux_recombination {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Gu Gv : α → PParabolic.HilbertVec n) (hm : AEStronglyMeasurable Gu μ)
    (hv : Integrable (fun y => ‖Gv y‖^(p.val-1)) μ)
    (hd : Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) μ) :
    Integrable (fun y => ‖Gu y‖^(p.val-1)) μ ∧
    (∫ y, ‖Gu y‖^(p.val-1) ∂μ) ≤ (2:ℝ)^(p.val-2)*
      ((∫ y, ‖Gv y‖^(p.val-1) ∂μ)+(∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂μ)) := by
  have hmeas := (Real.continuous_rpow_const (by linarith : 0 ≤ p.val-1)).comp_aestronglyMeasurable hm.norm
  have hdom : ∀ᵐ y ∂μ, ‖‖Gu y‖^(p.val-1)‖ ≤ (2:ℝ)^(p.val-2)*(‖Gv y‖^(p.val-1)+‖Gu y-Gv y‖^(p.val-1)) := by
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Wiener.Necessity.norm_power_flux_recombination p hp _ _
  have hi := ((hv.add hd).const_mul ((2:ℝ)^(p.val-2))).mono' hmeas hdom
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y, (2:ℝ)^(p.val-2)*(‖Gv y‖^(p.val-1)+‖Gu y-Gv y‖^(p.val-1)) ∂μ :=
      integral_mono_ae hi ((hv.add hd).const_mul _) (ae_of_all _ (fun y => Wiener.Necessity.norm_power_flux_recombination p hp _ _))
    _ = _ := by rw [integral_const_mul,integral_add hv hd]
end Wiener.Necessity
