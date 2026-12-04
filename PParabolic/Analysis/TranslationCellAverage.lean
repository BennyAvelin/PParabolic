/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Common-shift estimate for finite-cell averages in the Rellich compactness
argument. Mathlib's translation invariance, product-measure, and Fubini APIs
are used under their Apache 2.0 license. -/
module

public import PParabolic.Analysis.CellAverageError
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod
namespace Wiener
end Wiener
namespace Wiener.FiniteCell
end Wiener.FiniteCell


/-!
The actual finite-cell L¹ approximation error is bounded by one common
shift integral. All integrability is proved from the actual L¹ function and
finite shift volume. The result is a geometric analytic ingredient only.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

namespace Wiener.FiniteCell

variable {n : ℕ} {ι : Type*}

/-- Assuming `hfinite` gives finite shift volume, the translation difference
is jointly integrable because `(x,h) ↦ (x+h,h)` preserves volume times the
restricted shift measure. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.integrable_translation_difference (f : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (S : Set (Fin n → ℝ)) (hfinite : volume S < ∞) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f (z.1 + z.2) - f z.1|)
      (volume.prod (volume.restrict S)) := by
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hf := (L1.integrable_coeFn f).comp_fst (volume.restrict S)
  have ht := (measurePreserving_add_prod volume (volume.restrict S)).integrable_comp_of_integrable hf
  exact (ht.sub hf).abs

/-- Assuming `hfinite` gives finite shift volume and `hshift` contains every
within-cell difference, the pair difference is bounded by the shift integral
at each point of the cell. -/
private theorem integral_cell_pair_difference_le_shift
    (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell (volume : Measure (Fin n → ℝ)))
    (f : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (S : Set (Fin n → ℝ)) (hfinite : volume S < ∞)
    (hshift : ∀ x ∈ c.carrier, ∀ y ∈ c.carrier, y - x ∈ S)
    (x : Fin n → ℝ) (hx : x ∈ c.carrier) :
    (∫ y in c.carrier, |f x - f y|) ≤ ∫ h in S, |f (x + h) - f x| := by
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hi : IntegrableOn (fun h => |f (x + h) - f x|) S :=
    (((L1.integrable_coeFn f).comp_add_left x).integrableOn.sub (integrable_const _)).abs
  have hsub : (fun h => x + h) ⁻¹' c.carrier ⊆ S := by
    intro h hh
    simpa only [add_sub_cancel_left] using hshift x hx (x + h) hh
  calc
    _ = ∫ h in (fun h => x + h) ⁻¹' c.carrier, |f (x + h) - f x| := by
      simpa only [abs_sub_comm] using
        ((measurePreserving_add_left volume x).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft x).measurableEmbedding
          (fun y => |f y - f x|) c.carrier).symm
    _ ≤ _ := setIntegral_mono_set hi
      (Filter.Eventually.of_forall (fun h => abs_nonneg _))
      (Filter.Eventually.of_forall hsub)

/-- Assuming `hd` gives disjoint cells, `hmass` gives equal cell masses,
`hshift` contains every within-cell difference, and `hsupport` gives vanishing
outside the cells, the L¹ error of the averages is bounded by the common-shift
integral. No `L∞` or smoothness assumption is needed. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.norm_sub_averageLp_le_shift_integral [Fintype ι]
    (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell (volume : Measure (Fin n → ℝ)))
    (hd : Pairwise (Disjoint on fun i => (cells i).carrier))
    (m : ℝ≥0∞) (_hm : 0 < m) (_hmfinite : m < ∞)
    (hmass : ∀ i, volume (cells i).carrier = m)
    (S : Set (Fin n → ℝ)) (_hS : MeasurableSet S) (hfinite : volume S < ∞)
    (hshift : ∀ i, ∀ x ∈ (cells i).carrier, ∀ y ∈ (cells i).carrier, y - x ∈ S)
    (f : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (hsupport : ∀ᵐ x ∂volume, x ∉ ⋃ i, (cells i).carrier → f x = 0) :
    ‖f - PParabolic.Analysis.Internal.FiniteCell.averageLp cells f‖ ≤
      m.toReal⁻¹ * ∫ h in S, ∫ x, |f (x + h) - f x| := by
  classical
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hj := PParabolic.Analysis.Internal.FiniteCell.integrable_translation_difference f S hfinite
  have hg := hj.integral_prod_left
  have hcell (i : ι) :
      (∫ x in (cells i).carrier, ∫ y in (cells i).carrier, |f x - f y|) ≤
        ∫ x in (cells i).carrier, ∫ h in S, |f (x + h) - f x| := by
    let : IsFiniteMeasure (volume.restrict (cells i).carrier) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (cells i).mass_lt_top⟩
    apply integral_mono_ae (PParabolic.Analysis.Internal.FiniteCell.integrable_cell_pair_difference (cells i) f).integral_prod_left
      hg.integrableOn
    filter_upwards [ae_restrict_mem (cells i).measurableSet] with x hx
    exact Wiener.FiniteCell.integral_cell_pair_difference_le_shift (cells i) f S hfinite (hshift i) x hx
  calc
    _ ≤ ∑ i, (volume (cells i).carrier).toReal⁻¹ *
        ∫ x in (cells i).carrier, ∫ y in (cells i).carrier, |f x - f y| :=
      PParabolic.Analysis.Internal.FiniteCell.norm_sub_averageLp_le_sum_pair_difference cells hd f hsupport
    _ ≤ ∑ i, m.toReal⁻¹ *
        ∫ x in (cells i).carrier, ∫ h in S, |f (x + h) - f x| := by
      apply Finset.sum_le_sum
      intro i _
      rw [hmass i]
      exact mul_le_mul_of_nonneg_left (hcell i) (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = m.toReal⁻¹ * ∫ x in ⋃ i, (cells i).carrier,
        ∫ h in S, |f (x + h) - f x| := by
      rw [integral_iUnion_fintype (fun i => (cells i).measurableSet) hd
        (fun _ => hg.integrableOn), Finset.mul_sum]
    _ ≤ m.toReal⁻¹ * ∫ x, ∫ h in S, |f (x + h) - f x| := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact setIntegral_le_integral hg
        (Filter.Eventually.of_forall (fun x => integral_nonneg (fun h => abs_nonneg _)))
    _ = _ := by rw [integral_integral_swap hj]

end Wiener.FiniteCell
