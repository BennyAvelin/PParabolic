/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.SourceContracts
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Set Filter MeasureTheory Wiener
open scoped Topology CompactlySupported BoundedContinuousFunction
namespace Wiener.PotentialTheory

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.smooth_test_convergence_to_continuous_test {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (hbound : ∀ K : Set U, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μi i).real K ≤ C)
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ))) :
    ∀ f : C_c(U, ℝ), Tendsto (fun i => ∫ z : U, f z ∂μi i) atTop
      (𝓝 (∫ z : U, f z ∂μ)) := by
  intro f
  let e := PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f
  obtain ⟨K, hK, heK, hKU⟩ := exists_compact_between e.property.1 hU e.property.2
  obtain ⟨φ, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_sequence_in_compact e hK hKU heK
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKU)
  have hfL : tsupport f ⊆ L := by
    rw [← PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest hU f]
    exact (tsupport_comp_subset_preimage e.val continuous_subtype_val).trans
      (preimage_mono (heK.trans interior_subset))
  have hφL (j : ℕ) : tsupport (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j)) ⊆ L :=
    (tsupport_comp_subset_preimage (φ j).val continuous_subtype_val).trans
      (preimage_mono (hφK j))
  have hnorm : Tendsto (fun j ↦ ‖(PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j) - f).toBoundedContinuousFunction‖)
      atTop (𝓝 0) := by
    have hdiff (j : ℕ) : PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j) - f =
        PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest (φ j) - e) := by
      ext z
      change (φ j).val z.val - f z = (φ j).val z.val - PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f z.val
      rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply hU f z]
    simp only [hdiff, PParabolic.Analysis.Internal.PotentialTheory.norm_restrictContinuousTest_eq hU]
    change Tendsto (fun j ↦ ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j) - e.val‖) atTop (𝓝 0)
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hφ
  obtain ⟨C,hC,hCbound⟩ := hbound L hL
  have hμC : 0 ≤ μ.real L := measureReal_nonneg
  let A : ℝ := C + μ.real L + 1
  have hA : 0 < A := by dsimp [A]; linarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hδ : 0 < ε / (3*A) := by positivity
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp (hnorm (Iio_mem_nhds hδ))
  let g := PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j)
  have hnormj : ‖(g - f).toBoundedContinuousFunction‖ < ε / (3*A) := hj j le_rfl
  have hsmall : A * ‖(g-f).toBoundedContinuousFunction‖ < ε/3 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 3*A)).mp hnormj
    nlinarith
  have hleft (i : ℕ) : |(∫ z : U, f z ∂μi i) - ∫ z : U, g z ∂μi i| < ε/3 := by
    have hb := PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass (μi i) hL (g-f)
      ((tsupport_sub _ _).trans (union_subset (hφL j) hfL))
    simp only [CompactlySupportedContinuousMap.sub_apply] at hb
    rw [integral_sub g.integrable f.integrable, abs_sub_comm] at hb
    have hh : (μi i).real L * ‖(g-f).toBoundedContinuousFunction‖ ≤
        A * ‖(g-f).toBoundedContinuousFunction‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [A]; linarith [hCbound i]
    exact lt_of_le_of_lt (hb.trans hh) hsmall
  have hright : |(∫ z : U, g z ∂μ) - ∫ z : U, f z ∂μ| < ε/3 := by
    have hb := PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass μ hL (g-f)
      ((tsupport_sub _ _).trans (union_subset (hφL j) hfL))
    simp only [CompactlySupportedContinuousMap.sub_apply] at hb
    rw [integral_sub g.integrable f.integrable] at hb
    have hh : μ.real L * ‖(g-f).toBoundedContinuousFunction‖ ≤
        A * ‖(g-f).toBoundedContinuousFunction‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [A]; linarith
    exact lt_of_le_of_lt (hb.trans hh) hsmall
  have hg := hlim (φ j)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hg (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3)))
  refine ⟨N, fun i hi => ?_⟩
  have hmid : |(∫ z : U, g z ∂μi i) - ∫ z : U, g z ∂μ| < ε/3 := by
    simpa only [g, Metric.mem_ball, Real.dist_eq, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using hN i hi
  change dist (∫ z : U, f z ∂μi i) (∫ z : U, f z ∂μ) < ε
  rw [Real.dist_eq]
  have htri := abs_sub_le (∫ z : U, f z ∂μi i) (∫ z : U, g z ∂μi i) (∫ z : U, f z ∂μ)
  have htri' := abs_sub_le (∫ z : U, g z ∂μi i) (∫ z : U, g z ∂μ) (∫ z : U, f z ∂μ)
  linarith [hleft i]
/-- The compact-mass bound follows from finite total masses and their convergence. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.smooth_test_convergence_of_total_mass {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (hfin : ∀ i, μi i univ < ⊤) (hμfin : μ univ < ⊤)
    (htotal : Tendsto (fun i => μi i univ) atTop (𝓝 (μ univ)))
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ))) :
    ∀ f : C_c(U, ℝ), Tendsto (fun i => ∫ z : U, f z ∂μi i) atTop
      (𝓝 (∫ z : U, f z ∂μ)) := by
  apply PParabolic.Analysis.Internal.PotentialTheory.smooth_test_convergence_to_continuous_test U hU μi μ
  · intro K _hK
    have hreal := (ENNReal.tendsto_toReal (ne_of_lt hμfin)).comp htotal
    obtain ⟨B,hB⟩ := hreal.bddAbove_range
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro i
    exact (measureReal_mono (subset_univ K) (ne_of_lt (hfin i))).trans
      ((hB ⟨i,rfl⟩).trans (le_max_right _ _))
  · exact hlim

end Wiener.PotentialTheory
end
