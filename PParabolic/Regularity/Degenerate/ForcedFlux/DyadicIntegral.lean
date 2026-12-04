/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicCover
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Function
namespace Wiener.Necessity
/-- The actual dyadic bands account for the whole original gradient integral.
Genuine flux membership and zero-level vanishing are retained explicitly. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_dyadic_integral_hasSum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (p : PParabolic.Exponent) (w : α → ℝ)
    (hw : AEStronglyMeasurable w μ) (hn : ∀ᵐ y ∂μ, 0 ≤ w y)
    (g : α → PParabolic.HilbertVec n) (hi : Integrable (fun y => ‖g y‖^(p.val-1)) μ)
    (hz : ∀ᵐ y ∂μ, w y=0 → g y=0) (k0 : ℝ) (hk0 : 0 < k0) :
    HasSum (fun j : ℤ => ∫ y in {y | k0*(2:ℝ)^j < w y ∧ w y ≤ 2*(k0*(2:ℝ)^j)},
      ‖g y‖^(p.val-1) ∂μ) (∫ y, ‖g y‖^(p.val-1) ∂μ) := by
  have hL : ∀ j : ℤ, NullMeasurableSet {y | k0*(2:ℝ)^j < w y ∧ w y ≤ 2*(k0*(2:ℝ)^j)} μ := by
    intro j
    exact (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
      (nullMeasurableSet_le hw.aemeasurable aemeasurable_const)
  have hh := hasSum_integral_iUnion_ae hL
    ((PParabolic.Regularity.Internal.Necessity.forced_dyadic_bands_disjoint w k0 hk0).mono fun _ _ h => h.aedisjoint) hi.restrict
  rw [← PParabolic.Regularity.Internal.Necessity.forced_dyadic_band_cover w k0 hk0] at hh
  have he : (∫ y in {y | 0 < w y}, ‖g y‖^(p.val-1) ∂μ) = ∫ y, ‖g y‖^(p.val-1) ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hn,hz] with y hy hzy hnot
    have hw0 : w y=0 := le_antisymm (le_of_not_gt hnot) hy
    rw [hzy hw0,norm_zero,Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  rwa [he] at hh
end Wiener.Necessity
