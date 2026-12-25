/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener.SobolevTruncation
open scoped ENNReal NNReal Topology
namespace Wiener

private def smoothCap (M δ t : ℝ) : ℝ :=
  (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ t - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (t-M)) -
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (-t) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (-t-M))

private theorem smoothCap_zero (M δ : ℝ) : smoothCap M δ 0 = 0 := by
  simp only [smoothCap, neg_zero, sub_self]

private theorem smoothCap_smooth (M δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCap M δ) := by
  exact ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).sub
    ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).comp (contDiff_id.sub contDiff_const))).sub
    (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).comp contDiff_neg).sub
      ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).comp (contDiff_neg.sub contDiff_const)))

private theorem smoothCap_deriv (M δ t : ℝ) :
    deriv (smoothCap M δ) t =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ t - PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep M δ t + PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (-t) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep M δ (-t) := by
  have hp (s : ℝ) : HasDerivAt (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) s := by
    have h := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt 0 δ s).sub_const (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ 0)
    exact h
  have h₁ := (hp t).sub ((hp (t-M)).comp t ((hasDerivAt_id t).sub_const M))
  have h₂ := ((hp (-t)).comp t (hasDerivAt_neg t)).sub
    ((hp (-t-M)).comp t ((hasDerivAt_neg t).sub_const M))
  have hd := (h₁.sub h₂).deriv
  change deriv (smoothCap M δ) t = _ at hd
  rw [hd]
  simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep, sub_zero]
  ring

private theorem smoothCap_deriv_bound (M δ t : ℝ) :
    |deriv (smoothCap M δ) t| ≤ 4 := by
  rw [smoothCap_deriv]
  have h₁ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ t
  have h₂ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 δ t
  have h₃ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg M δ t
  have h₄ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one M δ t
  have h₅ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ (-t)
  have h₆ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 δ (-t)
  have h₇ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg M δ (-t)
  have h₈ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one M δ (-t)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem smoothCap_lipschitz (M δ : ℝ) : LipschitzWith 4 (smoothCap M δ) := by
  simpa using PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
    ((smoothCap_smooth M δ).of_le (by norm_num)) (smoothCap_deriv_bound M δ)

private theorem centeredApprox_zero_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ t = 0 := by
  simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox, intervalIntegral.integral_same, sub_zero]
  rw [intervalIntegral.integral_symm]
  have he : (∫ s in t..0, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) = 0 := by
    calc
      _ = ∫ _s in t..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith [hs.2])
      _ = 0 := intervalIntegral.integral_zero
  rw [he, neg_zero]

private theorem smoothCap_range {M : ℝ} (hM : 0 ≤ M) (δ t : ℝ) :
    |smoothCap M δ t| ≤ M := by
  have hmono : Monotone (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ) := by
    apply monotone_of_deriv_nonneg
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ).differentiable (by norm_num)
    · intro s
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ s
  have hlip : LipschitzWith 1 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ) := by
    simpa using PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ)
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le 0 δ)
  have hb (s : ℝ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (s-M) ∈ Icc 0 M := by
    constructor
    · exact sub_nonneg.mpr (hmono (by linarith))
    · have hd := hlip.dist_le_mul s (s-M)
      have hd' : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (s-M)| ≤ M := by
        simpa [Real.dist_eq, abs_of_nonneg hM] using hd
      exact (le_abs_self _).trans hd'
  have h₁ := hb t
  have h₂ := hb (-t)
  unfold smoothCap
  exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,h₂.1,h₂.2],
    by linarith [h₁.1,h₁.2,h₂.1,h₂.2]⟩

private theorem smoothCap_nonneg {M δ t : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (ht : 0 ≤ t) : 0 ≤ smoothCap M δ t := by
  have hmono : Monotone (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ) := by
    apply monotone_of_deriv_nonneg
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ).differentiable (by norm_num)
    · intro s
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ s
  unfold smoothCap
  rw [centeredApprox_zero_of_nonpos hδ (neg_nonpos.mpr ht),
    centeredApprox_zero_of_nonpos hδ (by linarith : -t-M ≤ 0)]
  simp only [sub_self, sub_zero]
  exact sub_nonneg.mpr (hmono (by linarith))

private theorem tendsto_smoothCap {M t : ℝ} (ht : |t| ≤ M) :
    Tendsto (fun k : ℕ => smoothCap M (1 / ((k : ℝ)+1)) t) atTop (𝓝 t) := by
  have h₁ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 t
  have h₂ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 (t-M)
  have h₃ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 (-t)
  have h₄ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 (-t-M)
  have hl : -M ≤ t := (abs_le.mp ht).1
  have hr : t ≤ M := (abs_le.mp ht).2
  have hmax : max t 0 - max (-t) 0 = t := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  simpa only [smoothCap, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self,
    max_eq_right (show t-M ≤ 0 by linarith),
    max_eq_right (show -t-M ≤ 0 by linarith), hmax] using (h₁.sub h₂).sub (h₃.sub h₄)

private theorem tendsto_gStep_moving {c t : ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 t)) (ht : t ≠ c) :
    Tendsto (fun k : ℕ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (1 / ((k : ℝ)+1)) (a k)) atTop
      (𝓝 (if c < t then 1 else 0)) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hct : c < t
  · rw [if_pos hct]
    have h₁ := (tendsto_order.1 ha).1 (c+(t-c)/2) (by linarith)
    have h₂ := hδlim.eventually_lt_const (show 0 < (t-c)/4 by linarith)
    apply tendsto_const_nhds.congr'
    filter_upwards [h₁,h₂] with k hk₁ hk₂
    exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one (hδ k) (by linarith)).symm
  · rw [if_neg hct]
    have htc : t < c := lt_of_le_of_ne (le_of_not_gt hct) ht
    have h₁ := (tendsto_order.1 ha).2 c htc
    apply tendsto_const_nhds.congr'
    filter_upwards [h₁] with k hk
    exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero (hδ k) (by linarith [(hδ k).le])).symm


private theorem smoothCap_norm_le (M δ t : ℝ) : |smoothCap M δ t| ≤ 4 * |t| := by
  have h := (smoothCap_lipschitz M δ).dist_le_mul t 0
  simpa [Real.dist_eq, smoothCap_zero] using h

private theorem tendsto_smoothCap_deriv_moving {M t : ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 t)) (ht : |t| < M) (ht0 : t ≠ 0) :
    Tendsto (fun k : ℕ => deriv (smoothCap M (1 / ((k : ℝ)+1))) (a k)) atTop
      (𝓝 1) := by
  have htm : t < M := (le_abs_self t).trans_lt ht
  have hntm : -t < M := (neg_le_abs t).trans_lt ht
  have h₁ := tendsto_gStep_moving (c := 0) ha ht0
  have h₂ := tendsto_gStep_moving (c := M) ha (ne_of_lt htm)
  have h₃ := tendsto_gStep_moving (c := 0) ha.neg (neg_ne_zero.mpr ht0)
  have h₄ := tendsto_gStep_moving (c := M) ha.neg (ne_of_lt hntm)
  have hsum := ((h₁.sub h₂).add h₃).sub h₄
  have hmt : ¬M < t := not_lt.mpr htm.le
  have hmnt : ¬M < -t := not_lt.mpr hntm.le
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · simpa only [smoothCap_deriv, if_neg hmt, if_neg hmnt, if_neg (not_lt.mpr hneg.le),
      if_pos (neg_pos.mpr hneg), sub_zero, zero_add] using hsum
  · simpa only [smoothCap_deriv, if_neg hmt, if_neg hmnt, if_pos hpos,
      if_neg (not_lt.mpr (neg_nonpos.mpr hpos.le)), sub_zero, add_zero] using hsum

private theorem cap_value_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) {f : α → ℝ} (hf : MemLp f p.q μ)
    {a : ℕ → α → ℝ} (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hv : Tendsto (fun k => eLpNorm (fun x => a k x-f x) p.q μ) atTop (𝓝 0))
    {M : ℝ} (hbound : ∀ᵐ x ∂μ, |f x| ≤ M) :
    Tendsto (fun k : ℕ => eLpNorm
      (fun x => smoothCap M (1 / ((k : ℝ)+1)) (a k x)-f x) p.q μ) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)
  have hcm (k : ℕ) : AEStronglyMeasurable (fun x => smoothCap M (δ k) (f x)) μ :=
    (smoothCap_smooth M (δ k)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have ham (k : ℕ) : AEStronglyMeasurable (fun x => smoothCap M (δ k) (a k x)) μ :=
    (smoothCap_smooth M (δ k)).continuous.comp_aestronglyMeasurable (ha k)
  have hs : Tendsto (fun k => eLpNorm (fun x => smoothCap M (δ k) (f x)-f x) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hcm hf (hf.const_mul 4)
    · intro k
      exact Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
          using smoothCap_norm_le M (δ k) (f x)
    · filter_upwards [hbound] with x hx
      exact tendsto_smoothCap hx
  have hd : Tendsto (fun k => eLpNorm
      (fun x => smoothCap M (δ k) (a k x)-smoothCap M (δ k) (f x)) p.q μ)
      atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 4) hv
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((ham k).sub (hcm k))
    exact Eventually.of_forall fun x => by
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (smoothCap_lipschitz M (δ k)).dist_le_mul (a k x) (f x)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hd.add hs) (fun _ => zero_le)
  intro k
  have he : (fun x => smoothCap M (δ k) (a k x)-f x) =
      (fun x => smoothCap M (δ k) (a k x)-smoothCap M (δ k) (f x)) +
      (fun x => smoothCap M (δ k) (f x)-f x) := by funext x; simp
  change eLpNorm (fun x => smoothCap M (δ k) (a k x)-f x) p.q μ ≤ _
  rw [he]
  exact eLpNorm_add_le Fact.out

private theorem cap_gradient_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) {f g : α → ℝ} (hg : MemLp g p.q μ)
    {a d : ℕ → α → ℝ} (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hd : ∀ k, AEStronglyMeasurable (d k) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 (f x)))
    (hstrong : Tendsto (fun k => eLpNorm (fun x => d k x-g x) p.q μ) atTop (𝓝 0))
    {M : ℝ} (hbound : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hzero : ∀ᵐ x ∂μ, (|f x| = M ∨ f x = 0) → g x = 0) :
    Tendsto (fun k : ℕ => eLpNorm (fun x =>
      deriv (smoothCap M (1 / ((k : ℝ)+1))) (a k x)*d k x-g x) p.q μ)
      atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)
  let A : ℕ → α → ℝ := fun k x => deriv (smoothCap M (δ k)) (a k x)
  have hAm (k : ℕ) : AEStronglyMeasurable (A k) μ :=
    (((smoothCap_smooth M (δ k)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).continuous_deriv
      (by norm_num)).comp_aestronglyMeasurable (ha k)
  have hAb (k : ℕ) (x : α) : |A k x| ≤ 4 := smoothCap_deriv_bound M (δ k) (a k x)
  have hB : Tendsto (fun k => eLpNorm (fun x => A k x*g x-g x) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (hAm k).mul hg.aestronglyMeasurable) hg (hg.const_mul 4)
    · intro k
      exact Eventually.of_forall fun x => by
        simp only [norm_mul, Real.norm_eq_abs, Pi.mul_apply,
          abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact mul_le_mul_of_nonneg_right (hAb k x) (abs_nonneg _)
    · filter_upwards [hae,hbound,hzero] with x hx hb hz
      change Tendsto (fun k => A k x*g x) atTop (𝓝 (g x))
      by_cases hg0 : g x = 0
      · simp only [hg0,mul_zero]; exact tendsto_const_nhds
      · have ht0 : f x ≠ 0 := fun he => hg0 (hz (Or.inr he))
        have hlt : |f x| < M := lt_of_le_of_ne hb (fun he => hg0 (hz (Or.inl he)))
        have ht := (tendsto_smoothCap_deriv_moving hx hlt ht0).mul_const (g x)
        simpa only [A,δ,one_mul] using ht
  have hE : Tendsto (fun k => eLpNorm (fun x => A k x*(d k x-g x)) p.q μ)
      atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 4) hstrong
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hAm k).mul ((hd k).sub hg.aestronglyMeasurable))
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply, Pi.sub_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAb k x) (norm_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hE.add hB) (fun _ => zero_le)
  intro k
  have he : (fun x => A k x*d k x-g x) =
      (fun x => A k x*(d k x-g x)) + (fun x => A k x*g x-g x) := by
    funext x; dsimp; ring
  change eLpNorm (fun x => A k x*d k x-g x) p.q μ ≤ _
  rw [he]
  exact eLpNorm_add_le Fact.out

private theorem zeroTrace_gradient_zero_on_level {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict D, u x = c → ∀ i, u.grad x i = 0 := by
  let w := PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) (subset_univ D) u
  let f : PParabolic.Space n → ℝ := w.toFun
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (w.grad x)
  have hf : MemLp f p.q volume := by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using w.memLp
  have hG : MemLp G p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using w.gradMemLp i
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn univ f (fun x => (G x).toVec) := w.hasWeakGradient
  have hz := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p hf hG hw c
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem hD.measurableSet] with x hx hxD hxc i
  have hfx : f x = c := by
    change D.indicator u.toFun x = c
    rw [indicator_of_mem hxD]
    exact hxc
  have hg := congrArg (fun v : PParabolic.HilbertVec n => v i) (hx hfx)
  change D.indicator (fun y => u.grad y i) x = 0 at hg
  rwa [indicator_of_mem hxD] at hg


theorem _root_.PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_approximation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂volume.restrict D, |u x| ≤ M) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ D ∧ ∀ x, |a k x| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x - u x) p.q (volume.restrict D))
        atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x - PParabolic.HilbertVec.ofVec (u.grad x))
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ u x) → ∀ k x, 0 ≤ a k x) := by
  classical
  have hbase : ∃ b : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (b k) ∧ HasCompactSupport (b k) ∧ tsupport (b k) ⊆ D) ∧
      Tendsto (fun k => eLpNorm (fun x => b k x-u x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (b k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q (volume.restrict D)) atTop (𝓝 0)) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ u x) → ∀ k x, 0 ≤ b k x) := by
    by_cases hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x
    · obtain ⟨b,hb,hv,hg⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_approximation p hD u hpos
      exact ⟨b,fun k => ⟨(hb k).1,(hb k).2.1,(hb k).2.2.1⟩,hv,hg,
        fun _ k x => (hb k).2.2.2 x⟩
    · exact ⟨u.approx,fun k => ⟨u.approx_smooth k,u.approx_hasCompactSupport k,
        u.approx_support_subset k⟩,u.tendsto_approx,u.tendsto_approx_grad,
        fun hh => False.elim (hpos hh)⟩
  obtain ⟨b,hb,hv,hg,hbpos⟩ := hbase
  have hbm (k : ℕ) : MemLp (b k) p.q (volume.restrict D) :=
    ((hb k).1.continuous.memLp_of_hasCompactSupport (hb k).2.1).restrict D
  obtain ⟨σ,hσ,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' hv).exists_seq_tendsto_ae
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  let a : ℕ → PParabolic.Space n → ℝ := fun k x => Wiener.smoothCap M (δ k) (b (σ k) x)
  have has (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) :=
    (Wiener.smoothCap_smooth M (δ k)).comp (hb (σ k)).1
  have hac (k : ℕ) : HasCompactSupport (a k) :=
    (hb (σ k)).2.1.comp_left (Wiener.smoothCap_zero M (δ k))
  have had (k : ℕ) : tsupport (a k) ⊆ D :=
    (tsupport_comp_subset (Wiener.smoothCap_zero M (δ k)) _).trans (hb (σ k)).2.2
  have hdf (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        deriv (Wiener.smoothCap M (δ k)) (b (σ k) x)*fderiv ℝ (b (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hd := (((Wiener.smoothCap_smooth M (δ k)).differentiable (by norm_num)) (b (σ k) x)).hasDerivAt.comp_hasFDerivAt x
      ((((hb (σ k)).1).differentiable (by norm_num)).differentiableAt.hasFDerivAt)
    change fderiv ℝ (Wiener.smoothCap M (δ k) ∘ b (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [hd.fderiv]
    rfl
  have hvalue : Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q (volume.restrict D))
      atTop (𝓝 0) :=
    Wiener.cap_value_tendsto p u.memLp (fun k => (hbm (σ k)).aestronglyMeasurable)
      (hv.comp hσ.tendsto_atTop) hu
  have hz₀ := Wiener.zeroTrace_gradient_zero_on_level p hD u 0
  have hzpos := Wiener.zeroTrace_gradient_zero_on_level p hD u M
  have hzneg := Wiener.zeroTrace_gradient_zero_on_level p hD u (-M)
  have hzero (i : Fin n) : ∀ᵐ x ∂volume.restrict D,
      (|u x| = M ∨ u x = 0) → u.grad x i = 0 := by
    filter_upwards [hz₀,hzpos,hzneg] with x hx₀ hxpos hxneg hx
    rcases hx with hx | hx
    · rcases le_total 0 (u x) with ht | ht
      · rw [abs_of_nonneg ht] at hx
        exact hxpos hx i
      · rw [abs_of_nonpos ht] at hx
        exact hxneg (by linarith) i
    · exact hx₀ hx i
  have hcoord (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    have hdmeas (k : ℕ) : AEStronglyMeasurable
        (fun x => fderiv ℝ (b (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) (volume.restrict D) :=
      ((((hb (σ k)).1).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
    have ht := Wiener.cap_gradient_tendsto p (u.gradMemLp i) (fun k => (hbm (σ k)).aestronglyMeasurable)
      hdmeas hae ((hg i).comp hσ.tendsto_atTop) hu (hzero i)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => by
      change deriv (Wiener.smoothCap M (δ k)) (b (σ k) x)*fderiv ℝ (b (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i =
        fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i
      rw [hdf]
  have hG : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    exact u.gradMemLp i
  refine ⟨a,fun k => ⟨has k,hac k,had k,fun x => Wiener.smoothCap_range hM (δ k) (b (σ k) x)⟩,
    hvalue,?_,?_⟩
  · apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (has k) (hac k)).sub hG).aestronglyMeasurable)
    intro i
    exact hcoord i
  · intro hnonneg k x
    exact Wiener.smoothCap_nonneg hM (hδ k) (hbpos hnonneg (σ k) x)

end Wiener
end
