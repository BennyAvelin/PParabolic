/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.LocalComparison
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Compactness.Lindelof
namespace ContDiffOn
end ContDiffOn

public section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

open Function

/-- A Borel set admits a disjoint Borel partition subordinate to any neighbourhood cover.
Every piece is retained; no boundary-nullity claim is required. -/
private theorem exists_measurable_partition_subordinate {d : ℕ}
    {U A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hUn : U.Nonempty) (V : U → Set (EuclideanSpace ℝ (Fin d)))
    (hVo : ∀ x, IsOpen (V x)) (hxV : ∀ x : U, (x : EuclideanSpace ℝ (Fin d)) ∈ V x) :
    ∃ (P : ℕ → Set (EuclideanSpace ℝ (Fin d))) (a : ℕ → U),
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ i, P i) = A ∧ (∀ i, P i ⊆ A ∧ P i ⊆ V (a i)) := by
  classical
  have : Nonempty U := hUn.to_subtype
  have hcover : U ⊆ ⋃ x : U, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, htc, htcover⟩ := (IsLindelof.of_coe (s := U)).elim_countable_subcover V hVo hcover
  obtain ⟨a, ha⟩ := countable_iff_exists_subset_range.mp htc
  let W : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i => V (a i)
  have hW : U ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (htcover hx)
    obtain ⟨i, rfl⟩ := ha hz
    exact mem_iUnion.mpr ⟨i, hxz⟩
  let P : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i => A ∩ disjointed W i
  have hPm : ∀ i, MeasurableSet (P i) := fun i =>
    hA.inter (MeasurableSet.disjointed (fun j => (hVo (a j)).measurableSet) i)
  have hPd : Pairwise (Disjoint on P) := by
    intro i j hij
    exact (disjoint_disjointed W hij).mono inter_subset_right inter_subset_right
  have hPU : (⋃ i, P i) = A := by
    dsimp [P]
    rw [← inter_iUnion, iUnion_disjointed]
    exact inter_eq_left.mpr (hAU.trans hW)
  exact ⟨P, a, hPm, hPd, hPU, fun i =>
    ⟨inter_subset_left, inter_subset_right.trans (disjointed_subset W i)⟩⟩

/-- Injectivity on the containing set preserves disjointness of all partition images. -/
private theorem Set.InjOn.pairwise_disjoint_images {E F : Type*} {U : Set E} {f : E → F}
    (hf : InjOn f U) {P : ℕ → Set E} (hP : ∀ i, P i ⊆ U)
    (hd : Pairwise (Disjoint on P)) : Pairwise (Disjoint on fun i => f '' P i) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hyx : y = x := hf (hP j hy) (hP i hx) heq
  exact Set.disjoint_left.mp (hd hij) hx (hyx ▸ hy)

/-- Area formula for injective C1 immersion patches, using Euclidean-normalized Hausdorff measure. -/
theorem _root_.PParabolic.Analysis.Internal.ContDiffOn.euclideanHausdorffMeasure_image_eq_lintegral_normDet_of_immersion
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U A : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hi : InjOn f U)
    (hrank : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (hA : MeasurableSet A) (hAU : A ⊆ U) :
    μHE[d] (f '' A) = ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  classical
  by_cases hUn : U.Nonempty
  · let J := fun x => ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet
    have hbounds (b : ℝ≥0) (hb : 1 < b) :
        μHE[d] (f '' A) ≤ (b : ℝ≥0∞)^(d+1) * (∫⁻ x in A, J x) ∧
        (∫⁻ x in A, J x) ≤ (b : ℝ≥0∞)^(d+1) * μHE[d] (f '' A) := by
      choose V hVo hxV hVU hcomp using fun x : U =>
        (PParabolic.Analysis.Internal.ContDiffOn.exists_local_area_integral_comparison (hf := hf) hU x.property (hrank x x.property) hb)
      obtain ⟨P, a, hPm, hPd, hPU, hPsub⟩ :=
        exists_measurable_partition_subordinate hA hAU hUn V hVo hxV
      have hPiU (i : ℕ) : P i ⊆ U := (hPsub i).1.trans hAU
      have hfi (i : ℕ) : MeasurableSet (f '' P i) :=
        (hPm i).image_of_continuousOn_injOn (hf.continuousOn.mono (hPiU i)) (hi.mono (hPiU i))
      have hfd := (Set.InjOn.pairwise_disjoint_images (hf := hi) hPiU hPd)
      have hmu : μHE[d] (f '' A) = ∑' i, μHE[d] (f '' P i) := by
        rw [← hPU, image_iUnion]
        exact measure_iUnion hfd hfi
      have hint : (∫⁻ x in A, J x) = ∑' i, ∫⁻ x in P i, J x := by
        rw [← hPU]
        exact lintegral_iUnion hPm hPd J
      constructor
      · rw [hmu, hint, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun i => (hcomp (a i) (P i) (hPm i) (hPsub i).2).1
      · rw [hmu, hint, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun i => (hcomp (a i) (P i) (hPm i) (hPsub i).2).2
    have ht (I : ℝ≥0∞) : Filter.Tendsto
        (fun b : ℝ≥0 => (b : ℝ≥0∞)^(d+1) * I)
        (nhdsWithin 1 (Ioi 1)) (nhds I) := by
      have h := ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.pow (ENNReal.continuous_coe.tendsto (1 : ℝ≥0)) (n := d+1))
        (b := I) (Or.inl (by simp))
      simpa only [ENNReal.coe_one, one_pow, one_mul] using h.mono_left nhdsWithin_le_nhds
    apply le_antisymm
    · apply ge_of_tendsto (ht (∫⁻ x in A, J x))
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact (hbounds b hb).1
    · apply ge_of_tendsto (ht (μHE[d] (f '' A)))
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact (hbounds b hb).2
  · have hAe : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hUn ⟨x, hAU hx⟩
    simp only [hAe, image_empty, measure_empty, setLIntegral_empty]
