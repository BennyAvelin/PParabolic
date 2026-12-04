/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.SphereCones
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace SpherePolar
end SpherePolar
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

/-! The exact Hausdorff identification of Haar sphere measure and its coordinate coefficient. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise
namespace SpherePolar
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.map_toSphere_eq_normalizedHausdorff (n : ℕ) (hn : 0 < n) :
    Measure.map (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      EuclideanSpace ℝ (Fin n)) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
    ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1) / (2 : ℝ≥0∞)^(n-1)) •
      (Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin n)))).restrict (Metric.sphere 0 1) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs]
  have h := PParabolic.Analysis.Internal.SpherePolar.normalizedHausdorffMeasure_sphere_cone n hn (Subtype.val ⁻¹' s)
    (hs.preimage measurable_subtype_coe)
  rw [Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe)]
  have him : Subtype.val '' (Subtype.val ⁻¹' s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      s ∩ Metric.sphere 0 1 := by
    ext x
    simp [and_comm]
  rw [him] at h
  simpa [Set.inter_comm] using h.symm
end SpherePolar
namespace Wiener.LocalEnergy.Singular
@[expose] def _root_.PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff (n d : ℕ) : Measure (PParabolic.HilbertVec n) :=
  (volume (PParabolic.euclideanBall (n := d) 1) / (2:ℝ≥0∞)^d) • Measure.hausdorffMeasure (d:ℝ)

theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.volume_euclideanBall_eq_hilbertBall (d : ℕ) (r : ℝ) :
    volume (PParabolic.euclideanBall (n := d) r) = volume (Metric.ball (0 : PParabolic.HilbertVec d) r) := by
  have h := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (Metric.isOpen_ball.measurableSet.nullMeasurableSet : NullMeasurableSet (Metric.ball (0 : PParabolic.HilbertVec d) r) volume)
  simpa only [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, Metric.ball, dist_zero_right,
    Set.preimage_ofPred_eq] using h

theorem _root_.PParabolic.Analysis.Internal.LocalEnergy.Singular.map_toSphere_eq_normalizedEuclideanHausdorff (n : ℕ) (hn : 2 ≤ n) :
    Measure.map (Subtype.val : Metric.sphere (0 : PParabolic.HilbertVec n) 1 → PParabolic.HilbertVec n)
      (volume : Measure (PParabolic.HilbertVec n)).toSphere =
      (PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff n (n-1)).restrict (Metric.sphere (0 : PParabolic.HilbertVec n) 1) := by
  rw [PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff, PParabolic.Analysis.LocalEnergy.Singular.volume_euclideanBall_eq_hilbertBall]
  exact PParabolic.Analysis.Internal.SpherePolar.map_toSphere_eq_normalizedHausdorff n (by omega)
end Wiener.LocalEnergy.Singular
