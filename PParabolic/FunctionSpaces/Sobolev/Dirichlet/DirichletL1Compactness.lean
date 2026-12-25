/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Finite-grid approximation and Dirichlet translation estimates yield the
ambient L¹ total boundedness result below.
Mathlib integration, Archimedean and metric covering APIs are Apache-2.0. -/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTranslation
import PParabolic.FunctionSpaces.Sobolev.FiniteGridShifts
import PParabolic.Analysis.TranslationCellAverage
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Total boundedness in ambient L¹ of arbitrary norm bounded families in the
actual Dirichlet space. All support, translation and approximation estimates
are produced internally. This does not assert compact embedding into H. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.DirichletSpace

private theorem integral_abs_translation_le {n : ℕ}
    (f : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) (h : PParabolic.Space n) {A : ℝ} (hA : 0 ≤ A)
    (hbound : eLpNorm (fun x => f (x + h) - f x) 1 volume ≤ ENNReal.ofReal A) :
    (∫ x, |f (x + h) - f x|) ≤ A := by
  have hi : Integrable (fun x => f (x + h) - f x) volume :=
    ((L1.integrable_coeFn f).comp_add_right h).sub (L1.integrable_coeFn f)
  have heq : (∫ x, |f (x + h) - f x|) =
      (eLpNorm (fun x => f (x + h) - f x) 1 volume).toReal := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, Real.norm_eq_abs] using
      integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable
  rw [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hA)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Every physically gradient-norm bounded Dirichlet family has totally bounded
canonical zero-extension range in ambient L¹, for every finite exponent p > 1.
The index type and radius are unrestricted. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_toZeroExtensionL1 {J : Type*}
    (v : J → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (R : ℝ) (hR : ∀ j, ‖v j‖ ≤ R) :
    TotallyBounded (Set.range fun j => (v j).toZeroExtensionL1) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C₀, Cₜ, _hC₀, hCₜ, hbounds⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_uniform_zeroExtensionL1_bounds (hn := hn) (p := p) (ho := ho) (hb := hb)
  let Rplus := max R 0
  have hRplus : 0 ≤ Rplus := le_max_right R 0
  obtain ⟨hnorm, htrans, hoff⟩ := hbounds v Rplus
    (fun j => (hR j).trans (le_max_left R 0))
  obtain ⟨B, _hB, hDB, hmeshes⟩ := PParabolic.Analysis.Internal.FiniteGrid.exists_enclosing_box_all_meshes hb
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let K := (2 : ℝ) ^ n * Cₜ * (n : ℝ) * Rplus
  obtain ⟨N, hNlarge⟩ := exists_nat_gt (max (n : ℝ) (K / (ε / 2)))
  have hnN : (n : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hNlarge
  have hNposR : 0 < (N : ℝ) := (Nat.cast_nonneg n).trans_lt hnN
  have hNpos : 0 < N := Nat.cast_pos.mp hNposR
  let h : ℝ := 1 / (N : ℝ)
  have hh : 0 < h := one_div_pos.mpr hNposR
  have hnh : (n : ℝ) * h ≤ 1 := by
    dsimp [h]
    rw [mul_one_div, div_le_one hNposR]
    exact hnN.le
  have hsmall : K * h < ε / 2 := by
    have hlarge : K / (ε / 2) < (N : ℝ) := (le_max_right _ _).trans_lt hNlarge
    have hmul : K < (N : ℝ) * (ε / 2) :=
      (div_lt_iff₀ (half_pos hε)).mp hlarge
    dsimp [h]
    rw [mul_one_div, div_lt_iff₀ hNposR]
    exact hmul.trans_eq (mul_comm _ _)
  obtain ⟨ι, hι, corner, hgeom, hdisj, _hsubset, hcover, hmass⟩ := hmeshes N hNpos
  let : Fintype ι := hι
  let cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell (volume : Measure (PParabolic.Space n)) := fun i =>
    ⟨PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) h, (hgeom i).2, (hmass i).2.1, (hmass i).2.2⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => (cells i).carrier)) := by
    intro i j hij
    exact hdisj (mem_univ i) (mem_univ j) hij
  have hsupport (j : J) : ∀ᵐ x ∂volume, x ∉ ⋃ i, (cells i).carrier →
      (v j).toZeroExtensionL1 x = 0 := by
    filter_upwards [hoff j, hcover] with x hx hc hxo
    apply hx
    intro hxD
    apply hxo
    exact hc.mp (hDB (subset_closure hxD))
  let S := PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h
  have hSfinite : volume S < ∞ := PParabolic.FunctionSpaces.Internal.FiniteGrid.volume_shiftBox_lt_top n hh.le
  have herror (j : J) :
      ‖(v j).toZeroExtensionL1 - PParabolic.Analysis.Internal.FiniteCell.averageLp cells (v j).toZeroExtensionL1‖ < ε / 2 := by
    have hinner (z : PParabolic.Space n) (hz : z ∈ S) :
        (∫ x, |(v j).toZeroExtensionL1 (x + z) - (v j).toZeroExtensionL1 x|) ≤
          Cₜ * ((n : ℝ) * h) * Rplus := by
      have hlen := PParabolic.FunctionSpaces.FiniteGrid.spatialLength_le_of_mem_shiftBox hz
      apply Wiener.DirichletSpace.integral_abs_translation_le _ _
        (mul_nonneg (mul_nonneg hCₜ (mul_nonneg (Nat.cast_nonneg n) hh.le)) hRplus)
      exact (htrans j z (hlen.trans hnh)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hCₜ) hRplus))
    have hjoint := PParabolic.Analysis.Internal.FiniteCell.integrable_translation_difference (v j).toZeroExtensionL1 S hSfinite
    let : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hSfinite⟩
    have hint : (∫ z in S, ∫ x,
        |(v j).toZeroExtensionL1 (x + z) - (v j).toZeroExtensionL1 x|) ≤
          (volume S).toReal * (Cₜ * ((n : ℝ) * h) * Rplus) := by
      calc
        _ ≤ ∫ _z in S, Cₜ * ((n : ℝ) * h) * Rplus := by
          apply integral_mono_ae hjoint.integral_prod_right (integrable_const _)
          filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.FiniteGrid.measurableSet_shiftBox n h)] with z hz
          exact hinner z hz
        _ = _ := by
          simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    have hraw := PParabolic.Analysis.Internal.FiniteCell.norm_sub_averageLp_le_shift_integral cells hd
      (ENNReal.ofReal (h ^ n)) (ENNReal.ofReal_pos.mpr (pow_pos hh n))
      ENNReal.ofReal_lt_top (fun i => (hmass i).1) S
      (PParabolic.FunctionSpaces.Internal.FiniteGrid.measurableSet_shiftBox n h) hSfinite
      (fun i x hx y hy => PParabolic.FunctionSpaces.Internal.FiniteGrid.sub_mem_shiftBox (corner i) hx hy)
      (v j).toZeroExtensionL1 (hsupport j)
    calc
      _ ≤ (ENNReal.ofReal (h ^ n)).toReal⁻¹ * (∫ z in S, ∫ x,
          |(v j).toZeroExtensionL1 (x + z) - (v j).toZeroExtensionL1 x|) := hraw
      _ ≤ (ENNReal.ofReal (h ^ n)).toReal⁻¹ *
          ((volume S).toReal * (Cₜ * ((n : ℝ) * h) * Rplus)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = K * h := by
        rw [ENNReal.toReal_ofReal (pow_nonneg hh.le _), ← mul_assoc,
          PParabolic.FunctionSpaces.Internal.FiniteGrid.normalized_shiftBox_volume n hh]
        dsimp [K]
        ring
      _ < ε / 2 := hsmall
  have htb := PParabolic.Analysis.Internal.FiniteCell.totallyBounded_range_averageLp cells
    (fun j => (v j).toZeroExtensionL1) hnorm
  obtain ⟨t, ht, htc⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  rintro f ⟨j, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (htc (mem_range_self j))
  apply mem_iUnion₂.mpr
  refine ⟨y, hyt, ?_⟩
  have hdist : dist (v j).toZeroExtensionL1
      (PParabolic.Analysis.Internal.FiniteCell.averageLp cells (v j).toZeroExtensionL1) < ε / 2 := by
    rw [dist_eq_norm]
    exact herror j
  exact (dist_triangle _ (PParabolic.Analysis.Internal.FiniteCell.averageLp cells (v j).toZeroExtensionL1) _).trans_lt
    (by have hy' := Metric.mem_ball.mp hy; linarith only [hdist, hy'])

end Wiener.DirichletSpace
