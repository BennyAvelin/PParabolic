/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import Mathlib.MeasureTheory.Measure.Support
import PParabolic.Analysis.TestFunctions.SmoothTestWeakConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of measures and integrals under common compact support. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal CompactlySupported
namespace Wiener.PotentialTheory
/-- Varying positive Radon measures on the actual open subtype, with no global ambient finiteness. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, (μi i).Regular] [μ.Regular]
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (S : Set U) (hS : IsCompact S)
    (hsupp : ∀ i, (μi i).support ⊆ S)
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, (φ : PParabolic.Space n × ℝ → ℝ) z.val ∂μi i) atTop
        (𝓝 (∫ z : U, (φ : PParabolic.Space n × ℝ → ℝ) z.val ∂μ))) :
    μ.support ⊆ S ∧ μ (Sᶜ) = 0 ∧
    (∀ i, (μi i) univ < ⊤) ∧ μ univ < ⊤ ∧
    Tendsto (fun i => (μi i) univ) atTop (𝓝 (μ univ)) ∧
    ∃ χ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z : U, z ∈ S → (χ : PParabolic.Space n × ℝ → ℝ) z.val = 1) ∧
      (∀ i, ENNReal.ofReal (∫ z : U, (χ : PParabolic.Space n × ℝ → ℝ) z.val ∂μi i) = (μi i) univ) ∧
      ENNReal.ofReal (∫ z : U, (χ : PParabolic.Space n × ℝ → ℝ) z.val ∂μ) = μ univ := by
  classical
  have hae (i) : ∀ᵐ z ∂μi i, z ∈ S := by
    have hh : ∀ᵐ z ∂μi i, z ∈ (μi i).support := (μi i).support_mem_ae_of_regular
    exact hh.mono (hsupp i)
  have hsupport : μ.support ⊆ S := by
    intro x hx
    by_contra hxs
    let V := U \ (Subtype.val '' S)
    have hV : IsOpen V := hU.sdiff (hS.image continuous_subtype_val).isClosed
    have hxV : x.val ∈ V := by
      refine ⟨x.property, ?_⟩
      rintro ⟨y, hy, he⟩
      exact hxs (Subtype.val_injective he ▸ hy)
    obtain ⟨χ, hχ01, hχone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hV isCompact_singleton
      (singleton_subset_iff.mpr hxV)
    let φ : PParabolic.Analysis.smoothTestSubmodule U := ⟨χ.val, χ.property.1, χ.property.2.1,
      χ.property.2.2.trans (fun _ h => h.1)⟩
    have hi (i) : (∫ z : U, φ.val z.val ∂μi i) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae i] with z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact (χ.property.2.2 hmem).2 ⟨z, hz, rfl⟩
    have hμ : (∫ z : U, φ.val z.val ∂μ) = 0 := by
      apply tendsto_nhds_unique (hlim φ)
      simpa only [hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    have hzero : (fun z : U => φ.val z.val) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun (z : U) => (hχ01 z.val).1)
        (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ)).mp hμ
    have hxone : φ.val x.val = 1 := by
      exact (subset_of_mem_nhdsSet hχone) (mem_singleton x.val)
    have hopen : IsOpen {z : U | 0 < φ.val z.val} :=
      isOpen_lt continuous_const (φ.property.1.continuous.comp continuous_subtype_val)
    have hnull : μ {z : U | 0 < φ.val z.val} = 0 := by
      apply measure_mono_null (fun z hz => ?_) (ae_iff.mp hzero)
      exact ne_of_gt hz
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨_, hopen.mem_nhds (by change 0 < φ.val x.val; rw [hxone]; norm_num), hnull⟩) hx
  have hμae : ∀ᵐ z ∂μ, z ∈ S := by
    have hh : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
    exact hh.mono hsupport
  have hfinite (ν : Measure U) [IsLocallyFiniteMeasure ν]
      (ha : ∀ᵐ z ∂ν, z ∈ S) : ν univ < ⊤ := by
    have hfull : ν S = ν univ := by
      apply measure_congr
      filter_upwards [ha] with z hz
      exact propext (iff_of_true hz (mem_univ z))
    rw [← hfull]
    exact hS.measure_lt_top
  obtain ⟨χ, _, hχone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU
    (hS.image continuous_subtype_val) (by rintro _ ⟨z, _, rfl⟩; exact z.property)
  have hone (z : U) (hz : z ∈ S) : χ.val z.val = 1 :=
    (subset_of_mem_nhdsSet hχone) ⟨z, hz, rfl⟩
  have hmass (ν : Measure U) [IsLocallyFiniteMeasure ν]
      (ha : ∀ᵐ z ∂ν, z ∈ S) :
      ENNReal.ofReal (∫ z : U, χ.val z.val ∂ν) = ν univ := by
    have he : (∫ z : U, χ.val z.val ∂ν) = (ν univ).toReal := by
      calc
        _ = ∫ _ : U, (1:ℝ) ∂ν := integral_congr_ae (ha.mono (fun z hz => hone z hz))
        _ = _ := by rw [integral_const]; simp only [smul_eq_mul, mul_one, measureReal_def]
    rw [he, ENNReal.ofReal_toReal (ne_of_lt (hfinite ν ha))]
  refine ⟨hsupport, ae_iff.mp hμae, fun i => hfinite (μi i) (hae i),
    hfinite μ hμae, ?_, χ, hone, fun i => hmass (μi i) (hae i), hmass μ hμae⟩
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim χ)
  have heq : (fun i => ENNReal.ofReal (∫ z : U, χ.val z.val ∂μi i)) =
      (fun i => (μi i) univ) := funext (fun i => hmass (μi i) (hae i))
  change Tendsto (fun i => ENNReal.ofReal (∫ z : U, χ.val z.val ∂μi i)) atTop
    (𝓝 (ENNReal.ofReal (∫ z : U, χ.val z.val ∂μ))) at ht
  rw [heq, hmass μ hμae] at ht
  exact ht
end Wiener.PotentialTheory


namespace PParabolic.Internal.TierA

/-- Common compact support and convergence on
smooth tests imply convergence of total masses and of integrals against every
compactly supported continuous test (manuscript, `lem:penalty`). -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tendsto_mass_and_integral_of_common_compact_support {n : ℕ} (Ω : Set (PParabolic.Space n × ℝ))
    (hΩ : IsOpen Ω) (ν : ℕ → Measure Ω) (μ : Measure Ω)
    [∀ j, IsLocallyFiniteMeasure (ν j)] [IsLocallyFiniteMeasure μ]
    [∀ j, Measure.Regular (ν j)] [Measure.Regular μ]
    (K : Set Ω) (hK : IsCompact K)
    (hνsupport : ∀ j, (ν j).support ⊆ K)
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) :
    Tendsto (fun j => (ν j) (Set.univ : Set Ω)) atTop
      (𝓝 (μ (Set.univ : Set Ω))) ∧
      ∀ f : C_c(Ω, ℝ),
        Tendsto (fun j => ∫ z : Ω, f z ∂ν j) atTop
          (𝓝 (∫ z : Ω, f z ∂μ)) := by
  obtain ⟨_hμsupport, _hμnull, hνfinite, hμfinite, hmass, _χ, _hχone,
      _hνmass, _hμmass⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      Ω hΩ ν μ K hK hνsupport hlim
  have htests :=
    PParabolic.Analysis.Internal.PotentialTheory.smooth_test_convergence_of_total_mass
      Ω hΩ ν μ hνfinite hμfinite hmass hlim
  exact ⟨hmass, htests⟩


end PParabolic.Internal.TierA


namespace PParabolic.Internal.TierC

/-- For a finite measure, uniform convergence on a set containing its support
implies convergence of integrals when each approximant is integrable and the
limit has absolute value at most one almost everywhere. -/
theorem _root_.PParabolic.Analysis.tendsto_integral_of_tendstoUniformlyOn_support
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [HereditarilyLindelofSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (K : Set α) (hK : μ.support ⊆ K)
    (F : ℕ → α → ℝ) (f : α → ℝ)
    (hFint : ∀ j, Integrable (F j) μ)
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ 1)
    (huni : TendstoUniformlyOn F f atTop K) :
    Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hFmeas : ∀ᶠ j in atTop, AEStronglyMeasurable (F j) μ := by
    filter_upwards with j
    exact (hFint j).1
  have hbound : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖F j x‖ ≤ (2 : ℝ) := by
    have huni1 : ∀ᶠ j in atTop, ∀ x ∈ K, dist (f x) (F j x) < 1 :=
      huni _ (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1))
    filter_upwards [huni1] with j hj
    filter_upwards [hfb, μ.support_mem_ae] with x hfx hx
    have hdist := hj x (hK hx)
    have hdiff : |F j x - f x| < 1 := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hdist
    have habs : |F j x| ≤ |F j x - f x| + |f x| := by
      calc
        |F j x| = ‖(F j x - f x) + f x‖ := by
          rw [Real.norm_eq_abs]
          congr 1
          ring
        _ ≤ ‖F j x - f x‖ + ‖f x‖ := norm_add_le _ _
        _ = |F j x - f x| + |f x| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [Real.norm_eq_abs]
    linarith
  have hboundInt : Integrable (fun _ : α => (2 : ℝ)) μ := by
    exact (integrable_const_iff).2
      (Or.inr ⟨IsFiniteMeasure.measure_univ_lt_top (μ := μ)⟩)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)) := by
    filter_upwards [μ.support_mem_ae] with x hx
    exact huni.tendsto_at (hK hx)
  exact tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (2 : ℝ))
    hFmeas hbound hboundInt hlim


/-- Uniform convergence on a common compact support implies convergence of
integrals against a finite regular measure. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tendsto_integral_of_uniformOn_compact_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.Regular μ] (K : Set X) (hK : IsCompact K)
    (hμK : μ K < ⊤) (hsupport : μ.support ⊆ K)
    (v : X → ℝ) (hv : ContinuousOn v K) (vs : ℕ → X → ℝ)
    (hvs : ∀ j, AEStronglyMeasurable (vs j) μ)
    (hlim : TendstoUniformlyOn vs v atTop K) :
    Tendsto (fun j => ∫ z, vs j z ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) := by
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae_of_regular
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    filter_upwards [hs] with z hz
    exact hsupport hz
  have hfinite : μ univ < ⊤ :=
    (measure_mono_ae (hae.mono (fun _ hz _ => hz))).trans_lt hμK
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  have hc : IsCompact ((fun z => |v z|) '' K) :=
    hK.image_of_continuousOn (continuous_abs.comp_continuousOn hv)
  obtain ⟨C, hC⟩ := hc.bddAbove
  have hC' : ∀ z ∈ K, |v z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hunif := (Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C + 1)
    (Eventually.of_forall hvs) ?_ (integrable_const _) ?_
  · filter_upwards [hunif] with j hj
    filter_upwards [hae] with z hz
    have hd : |v z - vs j z| < 1 := by simpa only [Real.dist_eq] using hj z hz
    have hb := abs_le.mp (hC' z hz)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hd).2], by linarith [(abs_lt.mp hd).1]⟩
  · filter_upwards [hae] with z hz
    exact hlim.tendsto_at hz

end PParabolic.Internal.TierC
