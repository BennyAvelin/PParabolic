/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) (r : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {y | (∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^p.val}

abbrev _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime (p : PParabolic.Exponent) :=
  Metric.Snowflaking ℝ p.val⁻¹ (inv_pos.mpr p.pos) (inv_le_one_of_one_le₀ p.one_lt.le)

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) : PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p :=
  (z.1, Metric.Snowflaking.toSnowflaking z.2)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) (r : ℝ) (hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r =
      PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p ⁻¹' Metric.ball (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p z) r := by
  ext y
  change ((∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^p.val) ↔
    dist (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p y) (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p z) < r
  rw [Prod.dist_eq, max_lt_iff]
  change _ ↔ dist y.1 z.1 < r ∧
    dist (Metric.Snowflaking.toSnowflaking y.2 : PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p)
      (Metric.Snowflaking.toSnowflaking z.2) < r
  rw [dist_pi_lt_iff hr, Metric.Snowflaking.dist_toSnowflaking_toSnowflaking,
    Real.rpow_inv_lt_iff_of_pos dist_nonneg hr.le p.pos]
  simp only [Real.dist_eq]
instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasurableSpace (p : PParabolic.Exponent) : MeasurableSpace (PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) :=
  borel (PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p)
instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeBorelSpace (p : PParabolic.Exponent) : BorelSpace (PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) := ⟨rfl⟩

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure (p : PParabolic.Exponent) : Measure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) :=
  Measure.map Metric.Snowflaking.toSnowflaking volume

private theorem parabolicTime_closedBall_preimage (p : PParabolic.Exponent) (z : PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p)
    (r : ℝ) (hr : 0 ≤ r) :
    Metric.Snowflaking.toSnowflaking ⁻¹' Metric.closedBall z r =
      Metric.closedBall z.val (r ^ p.val) := by
  ext t
  change dist (Metric.Snowflaking.toSnowflaking t : PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) z ≤ r ↔ _
  change dist t z.val ^ p.val⁻¹ ≤ r ↔ dist t z.val ≤ r ^ p.val
  exact Real.rpow_inv_le_iff_of_pos dist_nonneg hr p.pos

private theorem parabolicTimeMeasure_closedBall (p : PParabolic.Exponent) (z : PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p)
    (r : ℝ) (hr : 0 ≤ r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p (Metric.closedBall z r) = ENNReal.ofReal (2 * r ^ p.val) := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure, Measure.map_apply
    Metric.Snowflaking.continuous_toSnowflaking.measurable measurableSet_closedBall,
    parabolicTime_closedBall_preimage p z r hr, Real.volume_closedBall]

instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure_locallyFinite (p : PParabolic.Exponent) :
    IsLocallyFiniteMeasure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p) := by
  constructor
  intro z
  refine ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z zero_lt_one, ?_⟩
  rw [Wiener.LocalEnergy.Degenerate.parabolicTimeMeasure_closedBall p z 1 zero_le_one]
  exact ENNReal.ofReal_lt_top

instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure_doubling (p : PParabolic.Exponent) :
    IsUnifLocDoublingMeasure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p) := by
  constructor
  refine ⟨⟨2 ^ p.val, Real.rpow_nonneg (by norm_num) _⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr z
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [Wiener.LocalEnergy.Degenerate.parabolicTimeMeasure_closedBall p z (2*r) (mul_nonneg (by norm_num) hr0),
    Wiener.LocalEnergy.Degenerate.parabolicTimeMeasure_closedBall p z r hr0, Real.mul_rpow (by norm_num) hr0,
    mul_left_comm, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_coe.mpr (le_refl _)
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph {n : ℕ} (p : PParabolic.Exponent) :
    (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) :=
  (Homeomorph.refl (PParabolic.Space n)).prodCongr Metric.Snowflaking.homeomorph.symm

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure (n : ℕ) (p : PParabolic.Exponent) : Measure (PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) :=
  (volume : Measure (PParabolic.Space n)).prod (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_eq_map (n : ℕ) (p : PParabolic.Exponent) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p = Measure.map (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p) volume := by
  change (volume : Measure (PParabolic.Space n)).prod (Measure.map Metric.Snowflaking.toSnowflaking volume) = _
  rw [← Measure.map_id (μ := (volume : Measure (PParabolic.Space n))), Measure.map_prod_map]
  rfl
  all_goals fun_prop

instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_doubling (n : ℕ) (p : PParabolic.Exponent) :
    IsUnifLocDoublingMeasure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p) := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure
  infer_instance

instance _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_locallyFinite (n : ℕ) (p : PParabolic.Exponent) :
    IsLocallyFiniteMeasure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p) := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure
  infer_instance
private theorem parabolicTimeMeasure_ball (p : PParabolic.Exponent) (z : PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p)
    (r : ℝ) (hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p (Metric.ball z r) = ENNReal.ofReal (2 * r ^ p.val) := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure, Measure.map_apply
    Metric.Snowflaking.continuous_toSnowflaking.measurable measurableSet_ball]
  have he : Metric.Snowflaking.toSnowflaking ⁻¹' Metric.ball z r =
      Metric.ball z.val (r ^ p.val) := by
    ext t
    change dist t z.val ^ p.val⁻¹ < r ↔ dist t z.val < r ^ p.val
    exact Real.rpow_inv_lt_iff_of_pos dist_nonneg hr.le p.pos
  rw [he, Real.volume_ball]

private theorem parabolicMeasure_ball_eq_closedBall {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) (r : ℝ) (hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p (Metric.ball z r) = PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p (Metric.closedBall z r) := by
  rw [← ball_prod_same, ← closedBall_prod_same]
  change (volume : Measure (PParabolic.Space n)).prod (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p) _ =
    (volume : Measure (PParabolic.Space n)).prod (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicTimeMeasure p) _
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_pi_ball z.1 hr,
    Real.volume_pi_closedBall z.1 hr.le, parabolicTimeMeasure_ball p z.2 r hr,
    parabolicTimeMeasure_closedBall p z.2 r hr.le]

private theorem parabolicMeasure_ball_ae_closedBall {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p) (r : ℝ) (hr : 0 < r) :
    Metric.ball z r =ᵐ[PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p] Metric.closedBall z r := by
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
    (parabolicMeasure_ball_eq_closedBall p z r hr).ge measurableSet_ball.nullMeasurableSet
  rw [← closedBall_prod_same, PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure, Measure.prod_prod,
    parabolicTimeMeasure_closedBall p z.2 r hr.le, Real.volume_pi_closedBall z.1 hr.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
private theorem parabolic_closedBall_average_eq {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) (r : ℝ) (hr : 0 < r) :
    (⨍ y in Metric.closedBall (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p z) r,
      ‖u ((PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).symm y) - u z‖ ∂PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p) =
    (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
      ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r, |u y-u z| := by
  have he : (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph (n := n) p) ⁻¹'
      Metric.ball (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p z) r = PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r :=
    (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z r hr).symm
  rw [setAverage_eq, measureReal_def, ← parabolicMeasure_ball_eq_closedBall p _ r hr,
    ← setIntegral_congr_set (parabolicMeasure_ball_ae_closedBall p _ r hr),
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_eq_map, Measure.map_apply (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).measurable measurableSet_ball,
    ← Homeomorph.toMeasurableEquiv_coe,
    setIntegral_map_equiv (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).toMeasurableEquiv,
    Homeomorph.toMeasurableEquiv_coe, he]
  simp only [Homeomorph.symm_apply_apply, Real.norm_eq_abs, smul_eq_mul]

private theorem ae_parabolic_lebesgue_point_of_locallyIntegrable {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : LocallyIntegrable u volume) :
    ∀ᵐ z ∂volume,
      Tendsto (fun r : ℝ =>
        (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
          ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r, |u y-u z|)
        (𝓝[>] 0) (𝓝 0) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph (n := n) p
  let f : PParabolic.Space n × PParabolic.Equation.Internal.LocalEnergy.Degenerate.ParabolicTime p → ℝ := u ∘ e.symm
  have hf : LocallyIntegrable f (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_eq_map]
    apply (locallyIntegrable_map_homeomorph e).mpr
    simpa only [f, Function.comp_def, Homeomorph.symm_apply_apply] using hu
  have H := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure n p) hf 0
  rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_eq_map] at H
  have H' := ae_of_ae_map e.measurable.aemeasurable H
  filter_upwards [H'] with z hz
  have ht := hz (fun _ : ℝ => e z) (fun r : ℝ => r) tendsto_id
    (Eventually.of_forall (fun r : ℝ => by simp only [zero_mul, Metric.mem_closedBall, dist_self, le_refl]))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [f, e, Function.comp_def, Homeomorph.symm_apply_apply, PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicMeasure_eq_map] using
    parabolic_closedBall_average_eq p u z r hr
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) (W : Set (PParabolic.Space n × ℝ)) (hW : W ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r ⊆ W := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph (n := n) p
  have hn : e.symm ⁻¹' W ∈ 𝓝 (e z) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [Homeomorph.symm_apply_apply] using hW
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
  intro y hy
  have hy' : e y ∈ Metric.ball (e z) r := by
    exact (show y ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p ⁻¹' Metric.ball (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicEmbedding p z) r from
      (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z r hr.1) ▸ hy)
  have hm := hδ (Metric.ball_subset_ball hr.2.le hy')
  simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hm

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Degenerate.ae_parabolic_lebesgue_point {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : LocallyIntegrableOn u U volume) :
    ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun r : ℝ =>
        (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
          ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r, |u y-u z|)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V, hVopen, hcover, hInt⟩ := hu.exists_nat_integrableOn
  let W : ℕ → Set (PParabolic.Space n × ℝ) := fun k => V k ∩ U
  have hWopen (k : ℕ) : IsOpen (W k) := (hVopen k).inter hU
  have H (k : ℕ) := Wiener.LocalEnergy.Degenerate.ae_parabolic_lebesgue_point_of_locallyIntegrable p
    ((W k).indicator u) ((integrable_indicator_iff (hWopen k).measurableSet).mpr (hInt k)).locallyIntegrable
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr H), ae_restrict_mem hU.measurableSet]
    with z hz hzU
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (hcover hzU)
  have hzW : z ∈ W k := ⟨hzk, hzU⟩
  have hQ := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z (W k) ((hWopen k).mem_nhds hzW)
  apply (hz k).congr'
  filter_upwards [hQ, self_mem_nhdsWithin] with r hsub hr
  rw [indicator_of_mem hzW u]
  congr 1
  apply setIntegral_congr_fun
  · rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z r hr]
    exact (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous.measurable measurableSet_ball
  · intro y hy
    change |(W k).indicator u y - u z| = |u y-u z|
    rw [indicator_of_mem (hsub hy) u]
end Wiener.LocalEnergy.Degenerate

