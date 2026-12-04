/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.Isodiametric
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.HausdorffSphere
end Wiener.Analysis.HausdorffSphere

public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Analysis.HausdorffSphere

/-- The literal coefficient for diameter-power Hausdorff measure. -/
@[expose] def _root_.PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient (d : ℕ) : ENNReal :=
  volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d

private theorem euclideanHausdorffCoefficient_ne_zero (d : ℕ) : PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d ≠ 0 := by
  apply ENNReal.div_ne_zero.mpr
  exact ⟨(measure_ball_pos volume 0 zero_lt_one).ne', ENNReal.pow_ne_top (by norm_num)⟩

private theorem euclideanHausdorffCoefficient_ne_top (d : ℕ) : PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d ≠ ⊤ := by
  have hv : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    isBounded_ball.measure_lt_top.ne
  exact ENNReal.div_ne_top hv (pow_ne_zero _ (by norm_num))

/-- The scaled metric construction is literally the normalized Hausdorff measure. -/
private theorem mkMetric_coefficient_eq (d : ℕ) :
    (Measure.mkMetric (fun r : ENNReal => PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * r ^ (d : ℝ)) :
      Measure (EuclideanSpace ℝ (Fin d))) =
      PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d • Measure.hausdorffMeasure (d : ℝ) := by
  apply Measure.toOuterMeasure_injective
  rw [Measure.mkMetric_toOuterMeasure, Measure.smul_toOuterMeasure,
    Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
  exact OuterMeasure.mkMetric_smul (fun r : ENNReal => r ^ (d : ℝ))
    (euclideanHausdorffCoefficient_ne_top d) (euclideanHausdorffCoefficient_ne_zero d)

/-- Isodiametry gives the lower bound for normalized Hausdorff measure. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.HausdorffSphere.volume_le_normalizedHausdorffMeasure (d : ℕ) [NeZero d] :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d • Measure.hausdorffMeasure (d : ℝ) := by
  rw [← Wiener.Analysis.HausdorffSphere.mkMetric_coefficient_eq]
  apply Measure.le_mkMetric _ _ 1 zero_lt_one
  intro A _hdiam
  simpa only [ENNReal.rpow_natCast, PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient] using
    PParabolic.Analysis.Internal.EuclideanSpace.volume_le_unitBall_div_two_pow_mul_ediam_pow A

/-- A closed ball has diameter at most twice its radius. -/
private theorem ediam_closedBall_le_twice {E : Type*} [PseudoMetricSpace E] (x : E) (r : ℝ) :
    ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  have hy' : dist y x ≤ r := hy
  have hz' : dist x z ≤ r := by simpa only [mem_closedBall, dist_comm] using hz
  linarith [dist_triangle y x z]

/-- Ball-cover cost with the exact Euclidean coefficient. -/
private theorem coefficient_mul_twice_radius_pow_eq_volume_closedBall
    (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * ENNReal.ofReal (2 * r) ^ d = volume (closedBall x r) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,
    Measure.addHaar_ball volume x hr, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.ofReal_pow hr]
  rw [PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, mul_pow]
  calc
    _ = (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d *
        (2 : ENNReal) ^ d) * ENNReal.ofReal r ^ d := by ac_rfl
    _ = _ := by rw [ENNReal.div_mul_cancel (pow_ne_zero _ (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)), mul_comm]

private theorem coefficient_mul_ediam_closedBall_pow_le_volume
    (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * ediam (closedBall x r) ^ (d : ℝ) ≤
      volume (closedBall x r) := by
  rw [ENNReal.rpow_natCast]
  exact (mul_le_mul_right (pow_le_pow_left' (ediam_closedBall_le_twice x r) d)
    (PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d)).trans_eq
      (coefficient_mul_twice_radius_pow_eq_volume_closedBall d x hr)


/-- At each positive scale, the normalized Hausdorff outer content is at most volume.
Besicovitch supplies a full cover, including the null remainder, at arbitrarily small excess cost. -/
private theorem normalizedHausdorffContent_le_volume (d : ℕ) [NeZero d]
    (δ : ENNReal) (hδ : 0 < δ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (OuterMeasure.mkMetric'.pre
      (fun A : Set (EuclideanSpace ℝ (Fin d)) =>
        PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * ediam A ^ (d : ℝ)) δ) s ≤ volume s := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _hfinite
  obtain ⟨R, hR0, hRδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR0
  let f : EuclideanSpace ℝ (Fin d) → Set ℝ := fun _ => Ioo 0 ((R : ℝ) / 2)
  have hf : ∀ x ∈ s, ∀ η > 0, (f x ∩ Ioo 0 η).Nonempty := by
    intro x _hx η hη
    rw [show f x = Ioo 0 ((R : ℝ) / 2) from rfl, Ioo_inter_Ioo]
    exact nonempty_Ioo.mpr (by simpa only [max_self] using lt_min (half_pos hRpos) hη)
  obtain ⟨t, r, hcount, _hts, hgood, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (ENNReal.coe_ne_zero.mpr hε.ne') f s hf
  have hdiam (x : t) : ediam (closedBall x.val (r x.val)) ≤ δ := by
    have hr := hgood x.val x.property
    have hrR : 2 * r x.val ≤ (R : ℝ) := by linarith [hr.2]
    exact (ediam_closedBall_le_twice x.val (r x.val)).trans
      ((ENNReal.ofReal_le_ofReal hrR).trans
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hRδ.le))
  let μ := OuterMeasure.mkMetric'.pre
    (fun A : Set (EuclideanSpace ℝ (Fin d)) =>
      PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * ediam A ^ (d : ℝ)) δ
  calc
    μ s ≤ μ (⋃ x ∈ t, closedBall x (r x)) := measure_mono hcover
    _ ≤ ∑' x : t, μ (closedBall x.val (r x.val)) := measure_biUnion_le μ hcount _
    _ ≤ ∑' x : t, volume (closedBall x.val (r x.val)) := by
      apply ENNReal.tsum_le_tsum
      intro x
      exact (OuterMeasure.mkMetric'.pre_le (hdiam x)).trans
        (coefficient_mul_ediam_closedBall_pow_le_volume d x.val (hgood x.val x.property).1.le)
    _ ≤ volume s + ε := hsum

/-- Efficient ball covers give the reverse normalized Hausdorff bound. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.HausdorffSphere.normalizedHausdorffMeasure_le_volume (d : ℕ) [NeZero d] :
    PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d •
      (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))) ≤ volume := by
  rw [← Wiener.Analysis.HausdorffSphere.mkMetric_coefficient_eq]
  intro s
  rw [← OuterMeasure.coe_mkMetric]
  simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  exact iSup₂_le fun δ hδ => Wiener.Analysis.HausdorffSphere.normalizedHausdorffContent_le_volume d δ hδ s


/-- Every countable cover has at least the normalized diameter-power volume cost.
No smallness condition is needed; this in particular applies at every positive Hausdorff scale. -/
private theorem volume_le_tsum_normalized_diameter_cost (d : ℕ) [NeZero d]
    {ι : Type*} [Countable ι] (s : Set (EuclideanSpace ℝ (Fin d)))
    (C : ι → Set (EuclideanSpace ℝ (Fin d))) (hcover : s ⊆ ⋃ i, C i) :
    volume s ≤ ∑' i, PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d * ediam (C i) ^ (d : ℝ) := by
  calc
    volume s ≤ volume (⋃ i, C i) := measure_mono hcover
    _ ≤ ∑' i, volume (C i) := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum fun i => by
      simpa only [PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient, ENNReal.rpow_natCast] using
        PParabolic.Analysis.Internal.EuclideanSpace.volume_le_unitBall_div_two_pow_mul_ediam_pow (C i)

end Wiener.Analysis.HausdorffSphere
