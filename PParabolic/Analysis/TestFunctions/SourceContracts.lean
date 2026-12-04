/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Literal source contracts for the smooth-functional representation argument. -/

public section

open Set Filter MeasureTheory
open scoped Topology CompactlySupported BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- The explicit ambient ball and relative compact neighborhood supplied by openness. -/
private theorem exists_compact_ball_neighborhood (hU : IsOpen U) (x : PParabolic.Space n × ℝ) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ U ∧
      IsCompact (Metric.closedBall x r) ∧ Metric.closedBall x r ⊆ U ∧
      IsCompact (Subtype.val ⁻¹' Metric.closedBall x r : Set U) ∧
      (Subtype.val ⁻¹' Metric.closedBall x r : Set U) ∈ 𝓝 (⟨x, hx⟩ : U) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hr : 0 < ε / 2 := half_pos hε
  have hball : Metric.ball x (2 * (ε / 2)) ⊆ U := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hεU
  have hclosed : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith only [hε] : ε / 2 < ε)).trans hεU
  have hcompact := isCompact_closedBall x (ε / 2)
  refine ⟨ε / 2, hr, hball, hcompact, hclosed, ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hclosed)
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds x hr)

/-- Local compactness obtained from the explicit geometric neighborhoods. -/
private theorem locallyCompactSpace_of_compact_ball_neighborhood (hU : IsOpen U) :
    LocallyCompactSpace U := by
  let : WeaklyLocallyCompactSpace U := ⟨fun x ↦ by
    obtain ⟨r, _, _, _, _, hcompact, hnhds⟩ :=
      exists_compact_ball_neighborhood hU x.val x.property
    exact ⟨Subtype.val ⁻¹' Metric.closedBall x.val r, hcompact, hnhds⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Genuine zero extension preserves the uniform norm, even for the empty open set. -/
private theorem norm_extendContinuousTest_eq (hU : IsOpen U) (f : C_c(U, ℝ)) :
    ‖(PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f).val‖ = ‖f.toBoundedContinuousFunction‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    intro x
    change ‖PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x‖ ≤ ‖f.toBoundedContinuousFunction‖
    by_cases hx : x ∈ U
    · rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU f x hx]
      exact f.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f h)), norm_zero]
      exact norm_nonneg _
  · simpa only [PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest] using
      PParabolic.Analysis.Internal.PotentialTheory.norm_restrictContinuousTest_le (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f)

/-- Restriction of an ambient test supported in U also preserves the uniform norm. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.norm_restrictContinuousTest_eq (hU : IsOpen U) (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    ‖(PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f).toBoundedContinuousFunction‖ = ‖f.val‖ := by
  rw [← Wiener.PotentialTheory.norm_extendContinuousTest_eq hU, PParabolic.Analysis.Internal.PotentialTheory.extend_restrictContinuousTest]

/-- The original produced cutoff and its original T-value bound the intrinsic uniform norm. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_intrinsic_extension_order_zero_bound (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, χ.val x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ.val x = 1) ∧ 0 ≤ T χ ∧
      ∀ f : C_c(U, ℝ), tsupport (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f).val ⊆ K →
        |PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU f| ≤
          T χ * ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨χ, hχ01, hχK, hTχ, hbound⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_extension_order_zero_bound hU T hT hK hKU
  refine ⟨χ, hχ01, hχK, hTχ, fun f hfK ↦ ?_⟩
  change |PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f)| ≤ _
  simpa only [Wiener.PotentialTheory.norm_extendContinuousTest_eq] using hbound (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f) hfK

/-- Exact compact-mass error estimates and convergence, consuming the integral bridge. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.compact_integral_source (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {K : Set U} (hK : IsCompact K) (f : C_c(U, ℝ)) (hfK : tsupport f ⊆ K)
    (g : ℕ → C_c(U, ℝ)) (hgK : ∀ j, tsupport (g j) ⊆ K)
    (hg : Tendsto (fun j ↦ ‖(g j - f).toBoundedContinuousFunction‖) atTop (𝓝 0)) :
    μ K < ⊤ ∧ Integrable f μ ∧ (∀ j, Integrable (g j) μ) ∧
      (∀ j, |∫ z : U, (g j - f) z ∂μ| ≤
        (μ K).toReal * ‖(g j - f).toBoundedContinuousFunction‖) ∧
      Tendsto (fun j ↦ ∫ z : U, (g j - f) z ∂μ) atTop (𝓝 0) := by
  refine ⟨PParabolic.Analysis.Internal.PotentialTheory.compact_measure_lt_top μ hK, f.integrable, fun j ↦ (g j).integrable,
    fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass μ hK (g j - f)
      ((tsupport_sub _ _).trans (union_subset (hgK j) hfK)), ?_⟩
  have h := (PParabolic.Analysis.Internal.PotentialTheory.tendsto_integral_of_common_support μ hK f hfK g hgK hg).sub_const
    (∫ z : U, f z ∂μ)
  simpa only [CompactlySupportedContinuousMap.sub_apply,
    integral_sub (g _).integrable f.integrable, sub_self] using h

/-- The source route: one actual smooth sequence, compact-mass convergence, and the
characterization of the extension value force agreement on every intrinsic compact test. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.competitor_continuous_agreement_source (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
    (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, T φ = ∫ z : U, φ.val z.val ∂μ)
    (f : C_c(U, ℝ)) :
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU f =
      ∫ z : U, f z ∂μ := by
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
  have hint := PParabolic.Analysis.Internal.PotentialTheory.tendsto_integral_of_common_support μ hL f hfL
    (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j)) hφL hnorm
  have hTlim := PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU e hK hKU φ hφK hφ
  change PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU e = _
  exact tendsto_nhds_unique hTlim
    (by simpa only [hμ, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using hint)

/-- Full RMK on intrinsic Cc, with uniqueness among all locally finite regular measures. -/
private theorem existsUnique_regularMeasure_of_positive_continuousTest (hU : IsOpen U)
    (Λ : C_c(U, ℝ) →ₚ[ℝ] ℝ) :
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ f : C_c(U, ℝ), Λ f = ∫ z : U, f z ∂μ := by
  let : LocallyCompactSpace U := locallyCompactSpace_of_compact_ball_neighborhood hU
  refine ⟨RealRMK.rieszMeasure Λ, ⟨inferInstance, inferInstance, ?_⟩, ?_⟩
  · intro f
    exact (RealRMK.integral_rieszMeasure Λ f).symm
  · intro μ hμ
    let : IsLocallyFiniteMeasure μ := hμ.1
    let : Measure.Regular μ := hμ.2.1
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [RealRMK.integral_rieszMeasure]
    exact (hμ.2.2 f).symm

/-- Apply the full RMK-Cc contract to the constructed positive extension. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.existsUnique_regularMeasure_continuous_extension (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ) :
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ f : C_c(U, ℝ), PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU f =
        ∫ z : U, f z ∂μ :=
  Wiener.PotentialTheory.existsUnique_regularMeasure_of_positive_continuousTest hU
    (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU)

end Wiener.PotentialTheory
