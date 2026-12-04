/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandIntegrability
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
/-- Genuine Fubini identifies the clipped physical gradient moment with the
actual integrable truncation density; no infinite real-integral fallback. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_capped_gradient_moment {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {b T : ℝ}
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv) (k : ℝ) :
    (∫⁻ t, ∫⁻ x, ‖if A (x,t)-V (x,t) ≤ k then Gu (x,t)-Gv (x,t) else 0‖ₑ^p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) =
    ENNReal.ofReal (∫ y, if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := (PParabolic.Regularity.Internal.Necessity.raw_difference_band_integrable p A V Gu Gv hu hv k).1
  have he : (fun y : PParabolic.Space n × ℝ =>
      ‖if A y-V y ≤ k then Gu y-Gv y else 0‖ₑ^p.val) =
      (fun y => ENNReal.ofReal (if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0)) := by
    funext y
    split_ifs
    · rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,ofReal_norm]
    · simp [ENNReal.zero_rpow_of_pos p.pos]
  have hnn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ (if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0) := by
    exact Filter.Eventually.of_forall fun y => by split_ifs <;> positivity
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  have hm := hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change _ = ∫⁻ y, ENNReal.ofReal (if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0)
    ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))
  rw [lintegral_prod_symm _ hm]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  exact congrFun he (x,t)
end Wiener.Necessity
