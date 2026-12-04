/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandHolder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
/-- Holder on the actual strict/lower, closed/upper level band, with its energy
and measure obtained by restriction from genuine integrable densities. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.level_band_flux_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (g : α → PParabolic.HilbertVec n)
    (hi : Integrable (fun y => ‖g y‖^p.val) μ) (k E B : ℝ)
    (he : (∫ y, if w y ≤ 2*k then ‖g y‖^p.val else 0 ∂μ) ≤ E)
    (hb : μ.real {y | k < w y} ≤ B) :
    Integrable (fun y => ‖g y‖^(p.val-1)) (μ.restrict {y | k < w y ∧ w y ≤ 2*k}) ∧
    (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤
      E^((p.val-1)/p.val)*B^(1/p.val) := by
  let L := {y | k < w y ∧ w y ≤ 2*k}
  have hL : NullMeasurableSet L μ :=
    (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
      (nullMeasurableSet_le hw.aemeasurable aemeasurable_const)
  have hlev : NullMeasurableSet {y | w y ≤ 2*k} μ :=
    nullMeasurableSet_le hw.aemeasurable aemeasurable_const
  have hic : Integrable (fun y => if w y ≤ 2*k then ‖g y‖^p.val else 0) μ := by
    have hh := hi.indicator₀ hlev
    have heq : ({y | w y ≤ 2*k}.indicator (fun y => ‖g y‖^p.val)) =
        (fun y => if w y ≤ 2*k then ‖g y‖^p.val else 0) := by
      funext y
      exact Set.indicator_apply _ _ _
    rwa [heq] at hh
  have heq : (fun y => ‖g y‖^p.val) =ᵐ[μ.restrict L]
      (fun y => if w y ≤ 2*k then ‖g y‖^p.val else 0) := by
    filter_upwards [ae_restrict_mem₀ hL] with y hy
    exact (if_pos hy.2).symm
  have hE : (∫ y, ‖g y‖^p.val ∂μ.restrict L) ≤ E := by
    rw [integral_congr_ae heq]
    apply (integral_mono_measure Measure.restrict_le_self _ hic).trans he
    exact ae_of_all _ fun y => by
      change 0 ≤ if w y ≤ 2*k then ‖g y‖^p.val else 0
      split_ifs <;> positivity
  have hB : (μ.restrict L).real univ ≤ B := by
    calc
      _ = μ.real L := by simp only [measureReal_def,Measure.restrict_apply_univ]
      _ ≤ μ.real {y | k < w y} := measureReal_mono fun _ hy => hy.1
      _ ≤ B := hb
  obtain ⟨hfi,H⟩ := PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure (μ.restrict L) p g hi.restrict
  refine ⟨hfi,H.trans ?_⟩
  exact mul_le_mul
    (Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) hE
      (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le))
    (Real.rpow_le_rpow (measureReal_nonneg) hB (one_div_nonneg.mpr p.pos.le))
    (Real.rpow_nonneg (measureReal_nonneg) _) (Real.rpow_nonneg (le_trans
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) hE) _)
end Wiener.Necessity
