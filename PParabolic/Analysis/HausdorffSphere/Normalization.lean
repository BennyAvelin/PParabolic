/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.SmallBallCovering
public import Mathlib.Geometry.Euclidean.Volume.Measure
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.HausdorffSphere
end Wiener.Analysis.HausdorffSphere

public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace Wiener.Analysis.HausdorffSphere

private theorem normalizedHausdorffMeasure_eq_volume_of_neZero (d : ℕ) [NeZero d] :
    PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d •
      (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
  le_antisymm (PParabolic.Analysis.Internal.Analysis.HausdorffSphere.normalizedHausdorffMeasure_le_volume d) (PParabolic.Analysis.Internal.Analysis.HausdorffSphere.volume_le_normalizedHausdorffMeasure d)

/-- In dimension zero both measures give the unique point mass one. -/
private theorem hausdorffMeasure_zero_eq_volume :
    (Measure.hausdorffMeasure (0 : ℝ) : Measure (EuclideanSpace ℝ (Fin 0))) = volume := by
  rw [volume_euclideanSpace_eq_dirac (Fin 0)]
  apply Measure.ext
  intro s _hs
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [measure_empty]
  have hs : s = univ := Subsingleton.eq_univ_of_nonempty hne
  rw [hs]
  have hu : (univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
    ext x
    simp only [mem_univ, mem_singleton_iff, true_iff]
    exact Subsingleton.elim x 0
  rw [hu, Measure.hausdorffMeasure_zero_singleton]
  exact (Measure.dirac_apply_of_mem (mem_singleton 0)).symm

private theorem euclideanHausdorffCoefficient_zero : PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient 0 = 1 := by
  have hball : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    simp only [hx, mem_ball, dist_self, zero_lt_one, mem_univ]
  rw [PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient, hball, volume_euclideanSpace_eq_dirac (Fin 0)]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), pow_zero, div_one]

/-- Explicit normalization of diameter-power Hausdorff measure on every
Euclidean dimension, including zero. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.HausdorffSphere.normalizedHausdorffMeasure_eq_volume (d : ℕ) :
    ((volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d) •
      (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))) = volume := by
  change PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d • _ = _
  cases d with
  | zero => rw [Wiener.Analysis.HausdorffSphere.euclideanHausdorffCoefficient_zero, one_smul, Nat.cast_zero]; exact Wiener.Analysis.HausdorffSphere.hausdorffMeasure_zero_eq_volume
  | succ n => exact Wiener.Analysis.HausdorffSphere.normalizedHausdorffMeasure_eq_volume_of_neZero (n + 1)

/-- The scalar in Haar uniqueness is the explicit Euclidean coefficient. -/
private theorem addHaarScalarFactor_hausdorffMeasure_eq_coefficient (d : ℕ) :
    (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.hausdorffMeasure (d : ℝ)) : ENNReal) = PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d := by
  let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.hausdorffMeasure (d : ℝ)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have hH : H.IsAddHaarMeasure := by
    change (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure
    rw [← hdim]
    infer_instance
  have hH0 : H (closedBall 0 1) ≠ 0 := (measure_closedBall_pos H 0 zero_lt_one).ne'
  have hHfin : H (closedBall 0 1) ≠ ⊤ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  apply (ENNReal.mul_left_inj hH0 hHfin).mp
  have hhaar := Measure.isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) H
  have hnorm : PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient d • H = volume := PParabolic.Analysis.Internal.Analysis.HausdorffSphere.normalizedHausdorffMeasure_eq_volume d
  have heq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ (closedBall 0 1))
    (hhaar.symm.trans hnorm.symm)
  simpa only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] using heq

/-- Proved form of Mathlib's advertised scalar-factor formula, in the project namespace. -/
private theorem addHaarScalarFactor_hausdorffMeasure_eq (d : ℕ) :
    (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.hausdorffMeasure (d : ℝ)) : ENNReal) =
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
      volume (ball (0 : Fin d → ℝ) 1) := by
  rw [addHaarScalarFactor_hausdorffMeasure_eq_coefficient, PParabolic.Analysis.Internal.Analysis.HausdorffSphere.euclideanHausdorffCoefficient]
  congr 1
  have hball : ball (0 : Fin d → ℝ) 1 = Set.pi univ (fun _ => Ioo (-1 : ℝ) 1) := by
    rw [ball_pi _ zero_lt_one]
    simp only [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add]
  rw [hball, volume_pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, one_add_one_eq_two, ENNReal.ofReal_ofNat,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Wiener.Analysis.HausdorffSphere
