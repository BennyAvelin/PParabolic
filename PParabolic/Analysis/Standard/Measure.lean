/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

public section
open MeasureTheory Filter
namespace Wiener
-- Extended integrals retain infinite values. No unjustified toReal conversion.
 theorem _root_.PParabolic.Analysis.Internal.lintegral_liminf_nonnegative_real
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n)) (hpos : ∀ n x, 0 ≤ f n x) :
    (∀ n x, ENNReal.ofReal (f n x) = ENNReal.ofReal |f n x|) ∧
    (∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop := by
  refine ⟨fun n x => by rw [abs_of_nonneg (hpos n x)], ?_⟩
  exact lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hf n))
end Wiener

open MeasureTheory
open scoped ENNReal
namespace Wiener
-- Extended norms include the 1/infinity endpoints and infinite integrals.
 theorem _root_.PParabolic.Analysis.Internal.lintegral_absolute_product_holder
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q]
    (f g : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    (∫⁻ x, ENNReal.ofReal |f x * g x| ∂μ) ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hm := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf hg
  change eLpNorm (fun x => f x * g x) 1 μ ≤ _ at hm
  have hfg : AEStronglyMeasurable (fun x => f x * g x) μ := hf.mul hg
  rw [eLpNorm_one_eq_lintegral_eNorm hfg] at hm
  simpa only [Real.eNorm_eq_ofReal_abs] using hm
 theorem _root_.PParabolic.Analysis.Internal.lintegral_finite_absolute_product_holder
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k : ℕ) (p : Fin k → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : ∑ i, (p i)⁻¹ = 1)
    (f : Fin k → X → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    (∫⁻ x, ENNReal.ofReal |∏ i, f i x| ∂μ) ≤ ∏ i, eLpNorm (f i) (p i) μ := by
  classical
  have _ := hp
  have hprod (s : Finset (Fin k)) :
      eLpNorm (fun x => ∏ i ∈ s, f i x) (∑ i ∈ s, (p i)⁻¹)⁻¹ μ ≤
        ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, ENNReal.inv_zero]
      rw [eLpNorm_exponent_top (f := fun _ : X => (1 : ℝ)) aestronglyMeasurable_const]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun _ => by simp)
    | @insert i s hi ih =>
      let : ENNReal.HolderTriple (p i) (∑ j ∈ s, (p j)⁻¹)⁻¹
          (∑ j ∈ insert i s, (p j)⁻¹)⁻¹ :=
        ⟨by simp only [inv_inv, Finset.sum_insert hi]⟩
      have hm := eLpNorm_smul_le_mul_eLpNorm
        (p := p i) (q := (∑ j ∈ s, (p j)⁻¹)⁻¹)
        (r := (∑ j ∈ insert i s, (p j)⁻¹)⁻¹)
        (hf i) (Finset.aestronglyMeasurable_prod s (fun j _ => hf j))
      simp only [Finset.prod_insert hi] at hm ⊢
      have hm' : eLpNorm (fun x => f i x * ∏ j ∈ s, f j x)
          (∑ j ∈ insert i s, (p j)⁻¹)⁻¹ μ ≤
          eLpNorm (f i) (p i) μ * eLpNorm (fun x => ∏ j ∈ s, f j x)
            (∑ j ∈ s, (p j)⁻¹)⁻¹ μ := by
        have hfun : (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, f j := by
          funext x
          simp only [Finset.prod_apply]
        have hmul : (fun x => f i x * ∏ j ∈ s, f j x) = f i • ∏ j ∈ s, f j := by
          funext x
          simp only [smul_eq_mul, Pi.mul_apply, Finset.prod_apply]
        rw [hmul, hfun]
        exact hm
      exact hm'.trans (mul_le_mul_right ih _)
  have h := hprod Finset.univ
  have hm : AEStronglyMeasurable (fun x => ∏ i, f i x) μ :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ (fun j _ => hf j)
  rw [hsum, inv_one, eLpNorm_one_eq_lintegral_eNorm hm] at h
  simpa only [Real.eNorm_eq_ofReal_abs] using h
end Wiener

open MeasureTheory Filter Metric Topology
namespace Wiener
-- E=real is the scalar assertion; n=1 is time differentiation.
 theorem _root_.PParabolic.Analysis.Internal.ae_euclidean_strong_lebesgue_point
    (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : EuclideanSpace ℝ (Fin n) → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ => ⨍ y in closedBall x r, f y)
        (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 0,
    IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 0] with x hx hy
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ closedBall x (0 * r) :=
    Filter.Eventually.of_forall (fun r => by simp)
  exact ⟨hx (fun _ => x) id tendsto_id hmem,
    hy (fun _ => x) id tendsto_id hmem⟩
end Wiener

open Metric TopologicalSpace
namespace Wiener
 theorem _root_.PParabolic.Analysis.Internal.exists_countable_disjoint_five_ball_cover
    {X ι : Type*} [MetricSpace X] [SeparableSpace X]
    (t : Set ι) (x : ι → X) (r : ι → ℝ) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i ∧ r i ≤ R) :
    ∃ u : Set ι, u ⊆ t ∧ u.Countable ∧
      u.PairwiseDisjoint (fun i => ball (x i) (r i)) ∧
      (⋃ i ∈ t, ball (x i) (r i)) ⊆ ⋃ i ∈ u, ball (x i) (5 * r i) := by
  obtain ⟨u, hut, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t x r R
      (fun i hi => (hr i hi).2) 5 (by norm_num)
  refine ⟨u, hut, hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i hi => nonempty_ball.mpr (hr i (hut hi)).1), hd, ?_⟩
  intro z hz
  simp only [Set.mem_iUnion] at hz ⊢
  obtain ⟨i, hi, hz⟩ := hz
  obtain ⟨j, hj, hij⟩ := hc i hi
  exact ⟨j, hj, hij hz⟩
end Wiener

open MeasureTheory
open scoped CompactlySupported
namespace Wiener.PotentialTheory
 theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.existsUnique_regularMeasure_of_positive_functional
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃! μ : Measure X, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ f : C_c(X, ℝ), Λ f = ∫ x, f x ∂μ := by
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
end Wiener.PotentialTheory
