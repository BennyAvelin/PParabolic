/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimePairingCancellation

/-! Smooth symmetric temporal kernels, their self-convolutions, and finite window cancellation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace PParabolic.FunctionSpaces.Evolution
/-- For each positive width, construct a smooth, nonnegative, even, compactly supported probability kernel. -/
theorem exists_smooth_symmetric_probability_kernel (h : ℝ) (hh : 0 < h) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ t, 0 ≤ f t) ∧ (∫ t, f t) = 1 ∧ (∀ t, f (-t) = f t) ∧
      tsupport f ⊆ Ioo (-h) h := by
  let b : ContDiffBump (0 : ℝ) := ⟨h / 4, h / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := b.normed volume
  let f : ℝ → ℝ := fun x => (g x + g (-x)) / 2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff_normed
  have hgc : HasCompactSupport g := b.hasCompactSupport_normed
  have hgn (x : ℝ) : 0 ≤ g x := by
    exact div_nonneg b.nonneg (b.integral_pos (μ := volume)).le
  have hgs : tsupport g ⊆ Icc (-h / 2) (h / 2) := by
    rw [b.tsupport_normed_eq]
    simp [b, Real.closedBall_eq_Icc, neg_div]
  have hfn : HasCompactSupport (fun x : ℝ => g (-x)) :=
    hgc.comp_homeomorph (Homeomorph.neg ℝ)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hfni : Integrable (fun x : ℝ => g (-x)) :=
    (hg.comp contDiff_id.neg).continuous.integrable_of_hasCompactSupport hfn
  refine ⟨f, (hg.add (hg.comp contDiff_id.neg)).div_const 2,
    (by
      have heq : f = (g + fun x : ℝ => g (-x)) * (fun _ => (2 : ℝ)⁻¹) := by
        ext x
        simp [f, div_eq_mul_inv]
      rw [heq]
      exact (hgc.add hfn).mul_right), ?_, ?_, ?_, ?_⟩
  · intro t
    exact div_nonneg (add_nonneg (hgn t) (hgn (-t))) (by norm_num)
  · dsimp [f]
    rw [integral_div, integral_add hgi hfni, integral_neg_eq_self, b.integral_normed]
    norm_num
  · intro t
    dsimp [f]
    simp only [neg_neg]
    rw [add_comm]
  · have hsneg : tsupport (fun x : ℝ => g (-x)) ⊆ Icc (-h / 2) (h / 2) := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      have hx' : -x ∈ tsupport g := subset_tsupport g hx
      have hx'' := hgs hx'
      constructor <;> linarith [hx''.1, hx''.2]
    have hs : tsupport f ⊆ tsupport g ∪ tsupport (fun x : ℝ => g (-x)) := by
      simpa [f, div_eq_mul_inv] using
        (tsupport_mul_subset_left.trans (tsupport_add g (fun x : ℝ => g (-x))))
    intro x hx
    rcases hs hx with hx | hx
    · have hx' := hgs hx
      constructor <;> linarith [hx'.1, hx'.2]
    · have hx' := hsneg hx
      constructor <;> linarith [hx'.1, hx'.2]

/-- A chosen smooth symmetric probability kernel at each positive width. -/
noncomputable def smoothSymmetricProbabilityKernel : ℝ → ℝ → ℝ := fun h =>
  if hh : 0 < h then Classical.choose (exists_smooth_symmetric_probability_kernel h hh) else 0

/-- The selected symmetric kernel has unit mass, nonnegative values, and support in its width window. -/
theorem smoothSymmetricProbabilityKernel_spec (h : ℝ) (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothSymmetricProbabilityKernel h) ∧
      HasCompactSupport (smoothSymmetricProbabilityKernel h) ∧
      (∀ t, 0 ≤ smoothSymmetricProbabilityKernel h t) ∧
      (∫ t, smoothSymmetricProbabilityKernel h t) = 1 ∧
      (∀ t, smoothSymmetricProbabilityKernel h (-t) = smoothSymmetricProbabilityKernel h t) ∧
      tsupport (smoothSymmetricProbabilityKernel h) ⊆ Ioo (-h) h := by
  have hs := Classical.choose_spec (exists_smooth_symmetric_probability_kernel h hh)
  simpa [smoothSymmetricProbabilityKernel, hh] using hs

/-- Two successive time convolutions equal convolution with the kernel self-convolution κ ⋆ κ. -/
theorem double_time_convolution_eq_convolution_assoc
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hfm : AEStronglyMeasurable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) :
    ∀ t : ℝ,
      (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * κ (t-v)) =
      ∫ u : ℝ, f u * (κ ⋆[lsmul ℝ ℝ, volume] κ) (t-u) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let K : ℝ → ℝ := κ ⋆[L, volume] κ
  have hKc : HasCompactSupport K := hcκ.convolution L hcκ
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    hcκ.contDiff_convolution_right L hκ.continuous.locallyIntegrable hκ
  have hfg : ∀ᵐ y : ℝ ∂volume, ConvolutionExistsAt f κ y L volume :=
    Filter.Eventually.of_forall (hcκ.convolutionExists_right L hf hκ.continuous)
  have hgk : ∀ᵐ x : ℝ ∂volume,
      ConvolutionExistsAt (fun x => ‖κ x‖) (fun x => ‖κ x‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
    have hnorm : (fun x => ‖κ x‖) = κ := by
      funext x
      simp only [Real.norm_eq_abs, abs_of_nonneg (hκnonneg x)]
    rw [hnorm]
    exact Filter.Eventually.of_forall (hcκ.convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hκ.continuous.locallyIntegrable hκ.continuous)
  intro t
  have hfgk : ConvolutionExistsAt (fun x => ‖f x‖)
      ((fun x => ‖κ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun x => ‖κ x‖)) t
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    have hnorm : (fun x => ‖κ x‖) = κ := by
      funext x
      simp only [Real.norm_eq_abs, abs_of_nonneg (hκnonneg x)]
    rw [hnorm]
    exact hKc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (fun x => (hf x).norm) hKs.continuous t
  exact MeasureTheory.convolution_assoc L L L L
    (by intro x y z; simp only [L, lsmul_apply]; ring)
    hfm hκ.continuous.aestronglyMeasurable
    hκ.continuous.aestronglyMeasurable hfg hgk hfgk

/-- The derivative of the double time convolution is convolution with the derivative of the self-convolution κ ⋆ κ. -/
theorem deriv_double_time_convolution_eq_convolution_assoc
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hfm : AEStronglyMeasurable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (t : ℝ) :
    let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
      ∫ u : ℝ, f u * deriv K (t-u) := by
  let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
  have hKc : HasCompactSupport K := hcκ.convolution (lsmul ℝ ℝ) hcκ
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hκ.continuous.locallyIntegrable hκ
  have heq : (fun t => ∫ v : ℝ,
      (∫ u : ℝ, f u * κ (v-u)) * κ (t-v)) =
      (fun t => ∫ u : ℝ, f u * K (t-u)) :=
    funext (double_time_convolution_eq_convolution_assoc f κ hf hfm hκ hcκ hκnonneg)
  have hdouble :=
    PParabolic.Capacity.Internal.double_time_kernel_convolution_hasDerivAt
      f κ hf hκ hcκ t
  have hsingle := PParabolic.Capacity.Internal.time_kernel_convolution_hasDerivAt
    f K hf hKs hKc t
  rw [heq] at hdouble
  exact hdouble.unique hsingle

/-- The truncated pairing with the derivative of a symmetric convolution kernel vanishes. -/
theorem integral_symmetric_derivative_pairing_eq_zero
    (f κ : ℝ → ℝ) (hf : AEStronglyMeasurable f volume)
    (M a b : ℝ) (hM : 0 ≤ M) (hfbound : ∀ t, |f t| ≤ M)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (heven : ∀ t, κ (-t) = κ t) :
    let fT : ℝ → ℝ := (Icc a b).indicator f
    (∫ t : ℝ, fT t *
      (∫ v : ℝ, (∫ u : ℝ, fT u * κ (v-u)) * deriv κ (t-v))) = 0 := by
  let fT : ℝ → ℝ := (Icc a b).indicator f
  let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
  have hfm : AEStronglyMeasurable fT volume := hf.indicator measurableSet_Icc
  have hb : ∀ t, |fT t| ≤ M := by
    intro t
    by_cases ht : t ∈ Icc a b
    · rw [show fT t = f t from indicator_of_mem ht _]
      exact hfbound t
    · rw [show fT t = 0 from indicator_of_notMem ht _, abs_zero]
      exact hM
  have hfp : MemLp fT ∞ volume := memLp_top_of_bound hfm M
    (Filter.Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hb u)
  have hloc : LocallyIntegrable fT volume := hfp.locallyIntegrable Fact.out
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hκ.continuous.locallyIntegrable hκ
  have hKc : HasCompactSupport K := hcκ.convolution (lsmul ℝ ℝ) hcκ
  have hKeven (t : ℝ) : K (-t) = K t := by
    change (∫ u : ℝ, κ u * κ (-t-u)) = ∫ u : ℝ, κ u * κ (t-u)
    calc
      _ = ∫ u : ℝ, κ (-u) * κ (-t-(-u)) := by
        exact (MeasureTheory.integral_neg_eq_self
          (fun u : ℝ => κ u * κ (-t-u)) volume).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => by
          change κ (-u) * κ (-t-(-u)) = κ u * κ (t-u)
          rw [heven]
          have harg : -t-(-u) = -(t-u) := by ring
          rw [harg, heven]
  have hKder : Continuous (deriv K) := hKs.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := hKder.norm.bddAbove_range_of_hasCompactSupport hKc.deriv.norm
  let C' := max C 0
  have hKderBound (t : ℝ) : ‖deriv K t‖ ≤ C' :=
    le_trans (hC ⟨t, rfl⟩) (le_max_left _ _)
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc a b
  let G : ℝ × ℝ → ℝ := fun z => fT z.1 * fT z.2 * deriv K (z.1-z.2)
  have hGm : AEStronglyMeasurable G (volume.prod volume) := by
    have hder : AEStronglyMeasurable (fun z : ℝ × ℝ => deriv K (z.1-z.2))
        (volume.prod volume) :=
      (hKder.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact (hfm.comp_fst.mul hfm.comp_snd).mul hder
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hSc.measure_lt_top.ne
  have hFb (z : ℝ × ℝ) : ‖G z‖ ≤ M*M*C' := by
    change ‖fT z.1 * fT z.2 * deriv K (z.1-z.2)‖ ≤ M*M*C'
    rw [norm_mul, norm_mul]
    have h1 : ‖fT z.1‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb z.1
    have h2 : ‖fT z.2‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb z.2
    calc
      (‖fT z.1‖ * ‖fT z.2‖) * ‖deriv K (z.1-z.2)‖ ≤
          (M*M) * C' := by
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hM)
              (hKderBound _) (norm_nonneg _) (mul_nonneg hM hM)
      _ = M*M*C' := rfl
  have hGmS : AEStronglyMeasurable G (volume.restrict S) :=
    hGm.mono_measure (Measure.restrict_le_self)
  have hFlp : MemLp G 1 (volume.restrict S) :=
    MemLp.of_bound hGmS (M*M*C') (Filter.Eventually.of_forall hFb)
  have hFi : Integrable G (volume.restrict S) := memLp_one_iff_integrable.mp hFlp
  have hSmeas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hIndicator : S.indicator G = G := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hnot : z.1 ∉ Icc a b ∨ z.2 ∉ Icc a b := by
        simpa only [S, mem_prod, not_and_or] using hz
      rcases hnot with h1 | h2
      · have hzero : fT z.1 = 0 := indicator_of_notMem h1 _
        simp [G, hzero]
      · have hzero : fT z.2 = 0 := indicator_of_notMem h2 _
        simp [G, hzero]
  have hGint : Integrable G (volume.prod volume) := by
    have hh : Integrable (S.indicator G) (volume.prod volume) :=
      (integrable_indicator_iff hSmeas).2 hFi
    rw [hIndicator] at hh
    exact hh
  have hodd := PParabolic.Capacity.Internal.Necessity.even_kernel_deriv_neg
    K (hKs.differentiable (by norm_num)) hKeven
  have hcancel :=
    PParabolic.Capacity.Internal.Necessity.odd_kernel_time_pairing_integral_zero
      fT (deriv K) hodd hGint
  change (∫ t : ℝ, fT t *
    (∫ v : ℝ, (∫ u : ℝ, fT u * κ (v-u)) * deriv κ (t-v))) = 0
  calc
    _ = ∫ t : ℝ, fT t * (∫ u : ℝ, fT u * deriv K (t-u)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        have hderiv := deriv_double_time_convolution_eq_convolution_assoc
          fT κ hloc hfm hκ hcκ hκnonneg t
        change (∫ v : ℝ, (∫ u : ℝ, fT u * κ (v-u)) * deriv κ (t-v)) =
          ∫ u : ℝ, fT u * deriv K (t-u) at hderiv
        exact congrArg (fun x : ℝ => fT t * x) hderiv
    _ = ∫ t : ℝ, ∫ u : ℝ, fT t * fT u * deriv K (t-u) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change fT t * (∫ u : ℝ, fT u * deriv K (t-u)) =
          ∫ u : ℝ, fT t * fT u * deriv K (t-u)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => by ring
    _ = 0 := hcancel

end PParabolic.FunctionSpaces.Evolution

namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- The time-input rearrangement preserves null sets for the product measure. -/
theorem quasiMeasurePreserving_time_input {n : ℕ} (μ : Measure (Space n))
    [SFinite μ] :
    Measure.QuasiMeasurePreserving
      (fun z : (Space n × ℝ) × ℝ => (z.1.1, z.2))
      ((μ.prod (volume : Measure ℝ)).prod volume) (μ.prod volume) := by
  let ν : Measure ℝ := volume
  let hAssoc := MeasureTheory.measurePreserving_prodAssoc μ ν ν
  let hSwap : MeasurePreserving Prod.swap
      (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  let hId : MeasurePreserving (id : Space n → Space n) μ μ :=
    MeasurePreserving.id μ
  have hMap : MeasurePreserving
      (Prod.map (id : Space n → Space n) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      (μ.prod (ν.prod ν)) (μ.prod (ν.prod ν)) :=
    MeasurePreserving.prod hId hSwap
  have hPerm : MeasurePreserving
      (fun z : (Space n × ℝ) × ℝ => ((z.1.1, z.2), z.1.2))
      ((μ.prod ν).prod ν) ((μ.prod ν).prod ν) := by
    convert hAssoc.symm.comp (hMap.comp hAssoc) using 1
    rfl
  have hFst : Measure.QuasiMeasurePreserving Prod.fst
      ((μ.prod ν).prod ν) (μ.prod ν) :=
    Measure.quasiMeasurePreserving_fst
  have hcomp := QuasiMeasurePreserving.comp hFst hPerm.quasiMeasurePreserving
  change Measure.QuasiMeasurePreserving
    (fun z : (Space n × ℝ) × ℝ => (z.1.1, z.2))
    ((μ.prod ν).prod ν) (μ.prod ν) at hcomp
  exact hcomp

/-- Convolution in time with a continuous scalar kernel preserves almost everywhere strong measurability. -/
theorem aestronglyMeasurable_time_convolution {n : ℕ}
    (μ : Measure (Space n)) (F : Space n × ℝ → ℝ)
    (hF : AEStronglyMeasurable F (μ.prod volume))
    (k : ℝ → ℝ) (hk : Continuous k) [SFinite μ] :
    AEStronglyMeasurable
      (fun z : Space n × ℝ => ∫ s : ℝ, F (z.1,s) * k (z.2-s))
      (μ.prod volume) := by
  let H : (Space n × ℝ) × ℝ → ℝ := fun w =>
    F (w.1.1,w.2) * k (w.1.2-w.2)
  have hFpull : AEStronglyMeasurable (fun w : (Space n × ℝ) × ℝ =>
      F (w.1.1,w.2)) ((μ.prod volume).prod volume) := by
    exact hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_time_input μ)
  have hkmeas : Measurable (fun w : (Space n × ℝ) × ℝ =>
      k (w.1.2-w.2)) :=
    hk.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hH : AEStronglyMeasurable H ((μ.prod volume).prod volume) := by
    exact hFpull.mul hkmeas.aestronglyMeasurable
  exact hH.integral_prod_right'

/-- Bound the derivative pairing of two convolutions by the L¹ norm of the differentiated kernel. -/
theorem abs_double_convolution_derivative_le
    (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hfb : ∀ t, |f t| ≤ M)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    (hκmass : ∫ t, κ t = 1)
    (t : ℝ) :
    |∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)| ≤
      M * ∫ u : ℝ, |deriv κ u| := by
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hf M
    (Filter.Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hfb u)
  have hloc : LocallyIntegrable f volume := hfp.locallyIntegrable Fact.out
  have hkabs : (∫ u : ℝ, |κ u|) = 1 := by
    simp_rw [abs_of_nonneg (hκnonneg _)]
    exact hκmass
  have hinnerCont : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : ℝ => ∫ u : ℝ, f u * κ (v-u)) := by
    have heq : (fun v : ℝ => ∫ u : ℝ, f u * κ (v-u)) =
        f ⋆[lsmul ℝ ℝ, volume] κ := by
      funext v
      rfl
    rw [heq]
    exact hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hloc hκ
  have hinnerBound (v : ℝ) :
      |∫ u : ℝ, f u * κ (v-u)| ≤ M := by
    have h := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
      f κ hloc hκ.continuous hcκ M hfb v
    simpa only [hkabs, mul_one] using h
  have houter := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
    (fun v : ℝ => ∫ u : ℝ, f u * κ (v-u)) (deriv κ)
    hinnerCont.continuous.locallyIntegrable
    (hκ.continuous_deriv (by norm_num)) hcκ.deriv M hinnerBound t
  simpa only [integral_mul_const] using houter

end PParabolic.FunctionSpaces.Internal.Evolution
