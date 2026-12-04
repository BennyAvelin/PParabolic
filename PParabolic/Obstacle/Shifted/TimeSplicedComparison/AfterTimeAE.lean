/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The cutoff time is negligible in the source product measure. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c21_after_timeDomain_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y.2 ∈ Set.Ioo (0 : ℝ) d.T := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have ht : ∀ᵐ r ∂ν, r ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  have htime : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ, r ∈ Set.Ioo (0 : ℝ) d.T := by
    filter_upwards [ht] with r hr
    filter_upwards with x
    exact hr
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioo (0 : ℝ) d.T} :=
    measurableSet_preimage measurable_snd measurableSet_Ioo
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

private theorem c21_after_timeNe_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y.2 ≠ t.val := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have ht : ∀ᵐ r ∂ν, r ≠ t.val := by
    rw [ae_iff]
    have hset : {r : ℝ | ¬r ≠ t.val} = ({t.val} : Set ℝ) := by
      ext r
      simp
    rw [hset]
    change (volume.restrict (Set.Ioo (0 : ℝ) d.T)) {t.val} = 0
    rw [Measure.restrict_apply (measurableSet_singleton t.val)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t.val)
  have htime : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ, r ≠ t.val := by
    filter_upwards [ht] with r hr
    filter_upwards with x
    exact hr
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ≠ t.val} :=
    measurableSet_preimage measurable_snd (measurableSet_singleton t.val |>.compl)
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

/-- Product-a.e. time lies in the source interval and differs from the cutoff. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_regular_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y.2 ∈ Set.Ioo (0 : ℝ) d.T ∧ y.2 ≠ t.val := by
  filter_upwards [@Wiener.Resolutivity.Obstacle.c21_after_timeDomain_ae n p d, @Wiener.Resolutivity.Obstacle.c21_after_timeNe_ae n p d t] with y hd hn
  exact ⟨hd, hn⟩

end Wiener.Resolutivity.Obstacle
end
