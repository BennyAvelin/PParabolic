/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerOperator
public import PParabolic.Existence.Rothe.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Essential-supremum bounds for the abstract source and penalty controls. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

/-- An `L∞` function is bounded almost everywhere by its `Lp` norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cData_linf_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ (∞ : ℝ≥0∞) μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have htop : eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ ≠ (∞ : ℝ≥0∞) :=
    (Lp.memLp g).eLpNorm_ne_top
  have heq : eLpNormEssSup (g : α → ℝ) μ = ENNReal.ofReal ‖g‖ := by
    calc
      eLpNormEssSup (g : α → ℝ) μ = eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ :=
        (eLpNorm_exponent_top (Lp.memLp g).aestronglyMeasurable).symm
      _ = ENNReal.ofReal
          ((eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ).toReal) :=
        (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal ‖g‖ := by rw [Lp.norm_def]
  filter_upwards [enorm_ae_le_eLpNormEssSup (g : α → ℝ) μ] with x hx
  have h : ENNReal.ofReal ‖g x‖ ≤ ENNReal.ofReal ‖g‖ := by
    simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, heq] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

/-- Pointwise bounds follow from the `L∞` source controls on `q` and the
independent penalty coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceControlBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (H Q : ℝ)
    (hH : ‖d.coefficient_memLp.toLp d.coefficient‖ ≤ H)
    (hQ : ‖d.q‖ ≤ Q) :
    (∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.coefficient y‖ ≤ H) ∧
    (∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, |d.q y| + d.coefficient y ≤ Q + H) := by
  let h := d.coefficient_memLp
  have hh : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.coefficient y‖ ≤ H := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.cData_linf_ae_bound (h.toLp d.coefficient), h.coeFn_toLp]
      with y hy heq
    rw [heq] at hy
    exact hy.trans hH
  have hq : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.q y‖ ≤ Q := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.cData_linf_ae_bound d.q] with y hy
    exact hy.trans hQ
  refine ⟨hh, ?_⟩
  filter_upwards [hq, hh] with y hqy hhy
  have h1 : |d.q y| ≤ Q := by simpa only [Real.norm_eq_abs] using hqy
  have h2 : d.coefficient y ≤ H :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hhy)
  exact add_le_add h1 h2

end Wiener.Existence.Rothe
end
