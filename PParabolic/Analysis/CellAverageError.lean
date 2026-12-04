/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The finite-cell averaging error used in the Rellich compactness argument.
Mathlib's integration and product-measure APIs are used under Apache 2.0. -/
module

public import PParabolic.Analysis.FiniteCellCompactness
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.FiniteCell
end Wiener.FiniteCell


/-!
L¹ error of the literal finite-cell average, estimated by cellwise double
integrals. No boundedness of the function or approximation premise is used.
This is an analytic ingredient, not a compact embedding theorem.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

namespace Wiener.FiniteCell

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Absolute pairwise differences are integrable on the product of two copies
of a finite cell, directly from the actual L¹ function. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.integrable_cell_pair_difference (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    Integrable (fun z : α × α => |f z.1 - f z.2|)
      ((μ.restrict c.carrier).prod (μ.restrict c.carrier)) := by
  let : IsFiniteMeasure (μ.restrict c.carrier) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using c.mass_lt_top⟩
  have hf := PParabolic.Analysis.Internal.FiniteCell.integrableOn_l1 f c.carrier
  exact ((hf.comp_fst (μ.restrict c.carrier)).sub
    (hf.comp_snd (μ.restrict c.carrier))).abs

/-- The normalized integral triangle inequality at each point. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.abs_sub_cellAverage_le (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) (x : α) :
    |f x - PParabolic.Analysis.Internal.FiniteCell.cellAverage c f| ≤
      (μ c.carrier).toReal⁻¹ * ∫ y in c.carrier, |f x - f y| ∂μ := by
  have hc : (μ c.carrier).toReal ≠ 0 := c.toReal_mass_pos.ne'
  have hi : IntegrableOn (fun _ : α => f x) c.carrier μ :=
    integrableOn_const c.mass_lt_top.ne
  have heq : f x - PParabolic.Analysis.Internal.FiniteCell.cellAverage c f =
      (μ c.carrier).toReal⁻¹ * ∫ y in c.carrier, (f x - f y) ∂μ := by
    rw [integral_sub hi (PParabolic.Analysis.Internal.FiniteCell.integrableOn_l1 f c.carrier), integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, PParabolic.Analysis.Internal.FiniteCell.cellAverage]
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ.restrict c.carrier) (fun y => f x - f y))
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- The complete single-cell error estimate, with integrability proved internally. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.integral_abs_sub_cellAverage_le (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    (∫ x in c.carrier, |f x - PParabolic.Analysis.Internal.FiniteCell.cellAverage c f| ∂μ) ≤
      (μ c.carrier).toReal⁻¹ *
        ∫ x in c.carrier, ∫ y in c.carrier, |f x - f y| ∂μ ∂μ := by
  let : IsFiniteMeasure (μ.restrict c.carrier) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using c.mass_lt_top⟩
  have hl : IntegrableOn (fun x => |f x - PParabolic.Analysis.Internal.FiniteCell.cellAverage c f|) c.carrier μ :=
    ((PParabolic.Analysis.Internal.FiniteCell.integrableOn_l1 f c.carrier).sub (integrable_const _)).abs
  have hr := (PParabolic.Analysis.Internal.FiniteCell.integrable_cell_pair_difference c f).integral_prod_left
  calc
    _ ≤ ∫ x in c.carrier,
        (μ c.carrier).toReal⁻¹ * ∫ y in c.carrier, |f x - f y| ∂μ ∂μ :=
      integral_mono hl (hr.const_mul _) (PParabolic.Analysis.Internal.FiniteCell.abs_sub_cellAverage_le c f)
    _ = _ := integral_const_mul _ _

/-- Assuming `hd` makes the family pairwise disjoint, the finite sum agrees
almost everywhere on each cell with its normalized integral. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.averageLp_ae_on_cell [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ)
    (hd : Pairwise (Disjoint on fun i => (cells i).carrier)) (f : Lp ℝ 1 μ) (i : ι) :
    ∀ᵐ x ∂μ, x ∈ (cells i).carrier → PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x = PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f := by
  classical
  filter_upwards [PParabolic.Analysis.Internal.FiniteCell.averageLp_ae cells f] with x hx hxi
  rw [hx, Finset.sum_eq_single i]
  · simp only [PParabolic.Analysis.Internal.FiniteCell.cellAverage, indicator_of_mem hxi, mul_one]
  · intro j _ hji
    have hxj : x ∉ (cells j).carrier := fun hxj =>
      Set.disjoint_left.mp (hd hji) hxj hxi
    simp only [indicator_of_notMem hxj, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Off the union of the cells the whole average vanishes almost everywhere. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.averageLp_ae_off_cells [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    ∀ᵐ x ∂μ, x ∉ ⋃ i, (cells i).carrier → PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x = 0 := by
  classical
  filter_upwards [PParabolic.Analysis.Internal.FiniteCell.averageLp_ae cells f] with x hx hxo
  rw [hx]
  apply Finset.sum_eq_zero
  intro i _
  have hxi : x ∉ (cells i).carrier := fun hi => hxo (mem_iUnion.mpr ⟨i, hi⟩)
  simp only [indicator_of_notMem hxi, mul_zero]

/-- Assuming `hd` makes the cells pairwise disjoint and `hsupport` gives
almost-everywhere vanishing outside them, the L¹ error is bounded by the sum
of normalized cellwise pair differences. Cell masses may differ. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.norm_sub_averageLp_le_sum_pair_difference [Fintype ι]
    (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ)
    (hd : Pairwise (Disjoint on fun i => (cells i).carrier)) (f : Lp ℝ 1 μ)
    (hsupport : ∀ᵐ x ∂μ, x ∉ ⋃ i, (cells i).carrier → f x = 0) :
    ‖f - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f‖ ≤ ∑ i, (μ (cells i).carrier).toReal⁻¹ *
      ∫ x in (cells i).carrier, ∫ y in (cells i).carrier, |f x - f y| ∂μ ∂μ := by
  classical
  have he : Integrable (fun x => |f x - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x|) μ :=
    ((L1.integrable_coeFn f).sub (L1.integrable_coeFn (PParabolic.Analysis.Internal.FiniteCell.averageLp cells f))).abs
  have hoff : ∀ᵐ x ∂μ, x ∉ ⋃ i, (cells i).carrier →
      |f x - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x| = 0 := by
    filter_upwards [hsupport, PParabolic.Analysis.Internal.FiniteCell.averageLp_ae_off_cells cells f] with x hf ha hx
    rw [hf hx, ha hx, sub_self, abs_zero]
  calc
    ‖f - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f‖ = ∫ x, |f x - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x| ∂μ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub f (PParabolic.Analysis.Internal.FiniteCell.averageLp cells f)] with x hx
      rw [hx, Pi.sub_apply, Real.norm_eq_abs]
    _ = ∫ x in ⋃ i, (cells i).carrier, |f x - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x| ∂μ :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hoff).symm
    _ = ∑ i, ∫ x in (cells i).carrier, |f x - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f x| ∂μ :=
      integral_iUnion_fintype (fun i => (cells i).measurableSet) hd
        (fun _ => he.integrableOn)
    _ = ∑ i, ∫ x in (cells i).carrier, |f x - PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f| ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply setIntegral_congr_ae (cells i).measurableSet
      filter_upwards [PParabolic.Analysis.Internal.FiniteCell.averageLp_ae_on_cell cells hd f i] with x hx hxi
      rw [hx hxi]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => PParabolic.Analysis.Internal.FiniteCell.integral_abs_sub_cellAverage_le (cells i) f)

end Wiener.FiniteCell
