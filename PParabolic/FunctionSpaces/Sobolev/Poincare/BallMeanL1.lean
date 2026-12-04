/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PParabolic.Analysis.SpatialLpMollification
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PParabolic.FunctionSpaces.Sobolev.Poincare.L1Carrier
namespace Wiener
end Wiener
namespace Wiener.SpatialLpMollification
end Wiener.SpatialLpMollification

public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Wiener

private theorem poincareBall_eq_preimage_hilbertBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    PParabolic.FunctionSpaces.Internal.poincareBall x₀ R =
      (PParabolic.HilbertVec.ofVecL n) ⁻¹' Metric.ball (PParabolic.HilbertVec.ofVec x₀) R := by
  ext x
  change (‖PParabolic.HilbertVec.ofVec (x - x₀)‖ < R ↔
    ‖PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec x₀‖ < R)
  rfl

private theorem convex_poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    Convex ℝ (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) := by
  rw [poincareBall_eq_preimage_hilbertBall]
  exact (convex_ball (PParabolic.HilbertVec.ofVec x₀) R).linear_preimage (PParabolic.HilbertVec.ofVecL n).toLinearMap

/-- Inward contraction of the argument gives a Sobolev domain larger than the ball. -/
private theorem contraction_mem_poincareBall {n : ℕ} (x₀ x : PParabolic.Space n) {R a : ℝ}
    (ha : 0 < a) (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ (R / a)) :
    x₀ + a • (x - x₀) ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R := by
  change ‖PParabolic.HilbertVec.ofVec (x₀ + a • (x - x₀) - x₀)‖ < R
  have heq : x₀ + a • (x - x₀) - x₀ = a • (x - x₀) := by
    abel
  rw [heq]
  change ‖a • PParabolic.HilbertVec.ofVec (x - x₀)‖ < R
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  calc
    a * ‖PParabolic.HilbertVec.ofVec (x - x₀)‖ < a * (R / a) :=
      mul_lt_mul_of_pos_left hx ha
    _ = R := mul_div_cancel₀ R ha.ne'

theorem _root_.PParabolic.FunctionSpaces.Internal.dilation_buffer_pos {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (haone : a < 1) : 0 < R / a - R := by
  apply sub_pos.mpr
  exact (lt_div_iff₀ ha).mpr (by nlinarith only [hR, haone])

end Wiener

namespace Wiener

/-- All segment points stay in the same open Euclidean ball. -/
private theorem lineMap_mem_poincareBall {n : ℕ} (x₀ x y : PParabolic.Space n) {R t : ℝ}
    (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (hy : y ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R :=
  (convex_poincareBall x₀ R).segment_subset hx hy (lineMap_mem_segment ℝ x y ht)

/-- The Euclidean diameter bound used before integrating over pairs of points. -/
private theorem norm_sub_lt_two_mul_radius {n : ℕ} (x₀ x y : PParabolic.Space n) {R : ℝ}
    (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (hy : y ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :
    ‖PParabolic.HilbertVec.ofVec (y-x)‖ < 2 * R := by
  have heq : PParabolic.HilbertVec.ofVec (y-x) =
      PParabolic.HilbertVec.ofVec (y-x₀) - PParabolic.HilbertVec.ofVec (x-x₀) := by
    apply PiLp.ext
    intro i
    change y i-x i = (y i-x₀ i)-(x i-x₀ i)
    ring
  rw [heq]
  calc
    ‖PParabolic.HilbertVec.ofVec (y-x₀) - PParabolic.HilbertVec.ofVec (x-x₀)‖ ≤
        ‖PParabolic.HilbertVec.ofVec (y-x₀)‖ + ‖PParabolic.HilbertVec.ofVec (x-x₀)‖ := norm_sub_le _ _
    _ < R+R := add_lt_add hy hx
    _ = 2*R := (two_mul R).symm

end Wiener

open Filter
open scoped Topology
namespace Wiener

/-- The inward affine argument stays in the original open ball. -/
private theorem contraction_mem_same_ball {n : ℕ} (x₀ x : PParabolic.Space n) {R a : ℝ}
    (hR : 0 < R) (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    x₀+a • (x-x₀) ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R := by
  have hx₀ : x₀ ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R := by simpa [PParabolic.FunctionSpaces.Internal.poincareBall] using hR
  have hh := lineMap_mem_poincareBall x₀ x₀ x hx₀ hx ha
  simpa only [AffineMap.lineMap_apply_module', add_comm] using hh

/-- Continuous profiles are continuous in L1 under inward argument contraction. -/
private theorem tendsto_integral_norm_continuous_ball_contraction {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    {g : PParabolic.Space n → X} (hg : Continuous g) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖g (x₀+a k • (x-x₀))-g x‖) atTop (𝓝 0) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  have hBc : IsCompact (closure B) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x₀ R).closure
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hg.continuousOn
  have hbound (k : ℕ) : ∀ᵐ x ∂volume.restrict B,
      ‖‖g (x₀+a k • (x-x₀))-g x‖‖ ≤ 2*C := by
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hmem := contraction_mem_same_ball x₀ x hR hx (ha k)
    have h1 := hC _ (subset_closure hmem)
    have h2 := hC x (subset_closure hx)
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun x => ‖g (x₀+a k • (x-x₀))-g x‖) (volume.restrict B) := by
    have hc : Continuous (fun x : PParabolic.Space n => ‖g (x₀+a k • (x-x₀))-g x‖) := by
      fun_prop
    exact hc.aestronglyMeasurable
  have hlim : ∀ᵐ x ∂volume.restrict B,
      Tendsto (fun k => ‖g (x₀+a k • (x-x₀))-g x‖) atTop (𝓝 (0:ℝ)) := by
    apply Filter.Eventually.of_forall
    intro x
    have hh : Tendsto (fun k => x₀+a k • (x-x₀)) atTop (𝓝 x) := by
      simpa only [one_smul, add_sub_cancel] using
        (show Tendsto (fun _ : ℕ => x₀) atTop (𝓝 x₀) from tendsto_const_nhds).add
          (halim.smul_const (x-x₀))
    have hhg := (hg.tendsto x).comp hh
    simpa only [sub_self, norm_zero] using! (hhg.sub
      (show Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) from tendsto_const_nhds)).norm
  have hi : Integrable (fun _ : PParabolic.Space n => 2*C) (volume.restrict B) :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ : PParabolic.Space n => 2*C) hmeas hi hbound hlim

end Wiener

namespace Wiener

/-- The exact Jacobian formula for a translated dilation in spatial coordinates. -/
private theorem integral_affine_smul {n : ℕ} (g : PParabolic.Space n → ℝ) (b : PParabolic.Space n)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, g (b+a • x)) = (a^n)⁻¹ * ∫ z, g z := by
  have heq := Measure.integral_comp_smul_of_nonneg volume (fun z => g (b+z)) a
    (hR := ha.le)
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, integral_add_left_eq_self] using heq

/-- A restricted affine integral of a nonnegative profile is bounded by its full integral. -/
private theorem setIntegral_affine_smul_le {n : ℕ} {g : PParabolic.Space n → ℝ}
    (hg : Integrable g volume) (hgn : ∀ z, 0 ≤ g z) (S : Set (PParabolic.Space n))
    (b : PParabolic.Space n) {a : ℝ} (ha : 0 < a) :
    (∫ x in S, g (b+a • x)) ≤ (a^n)⁻¹ * ∫ z, g z := by
  have hshift : Integrable (fun z => g (b+z)) volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving
      (measurePreserving_add_left volume b))
  have hcomp : Integrable (fun z => g (b+a • z)) volume := hshift.comp_smul ha.ne'
  calc
    (∫ x in S, g (b+a • x)) ≤ ∫ x, g (b+a • x) :=
      setIntegral_le_integral hcomp (Filter.Eventually.of_forall fun x => hgn _)
    _ = _ := integral_affine_smul g b ha

/-- On the second half of the segment parameter, the Jacobian loss is uniformly 2^n. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.setIntegral_affine_smul_le_two_pow {n : ℕ} {g : PParabolic.Space n → ℝ}
    (hg : Integrable g volume) (hgn : ∀ z, 0 ≤ g z) (S : Set (PParabolic.Space n))
    (b : PParabolic.Space n) {a : ℝ} (ha : (1:ℝ)/2 ≤ a) :
    (∫ x in S, g (b+a • x)) ≤ (2:ℝ)^n * ∫ z, g z := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hi : a⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ha0).mpr (by linarith only [ha])
  have hpow : (a^n)⁻¹ ≤ (2:ℝ)^n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha0.le) hi n
  exact (Wiener.setIntegral_affine_smul_le hg hgn S b ha0).trans
    (mul_le_mul_of_nonneg_right hpow (integral_nonneg hgn))

end Wiener

namespace Wiener

/-- Restricted substitution on the full inverse-image domain, with the exact Jacobian. -/
private theorem setIntegral_affine_preimage {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) (g : PParabolic.Space n → ℝ) (b : PParabolic.Space n)
    {a : ℝ} (ha : 0 < a) :
    (∫ x in (fun x => b+a • x) ⁻¹' D, g (b+a • x)) =
      (a^n)⁻¹ * ∫ z in D, g z := by
  have hcont : Continuous (fun x : PParabolic.Space n => b+a • x) := by fun_prop
  have hpre : MeasurableSet ((fun x : PParabolic.Space n => b+a • x) ⁻¹' D) :=
    hD.preimage hcont.measurable
  rw [← integral_indicator hpre, ← integral_indicator hD]
  have heq : ((fun x => b+a • x) ⁻¹' D).indicator (fun x => g (b+a • x)) =
      fun x => D.indicator g (b+a • x) := by
    rfl
  rw [heq]
  exact integral_affine_smul (D.indicator g) b ha

end Wiener

open ContinuousLinearMap
open scoped Convolution
namespace Wiener.SpatialLpMollification
variable {n : ℕ} {X : Type*} [NormedAddCommGroup X]

/-- Translation continuity at the endpoint, independent of Exponent. -/
private theorem tendsto_eLpNorm_translate_sub_l1 {f : PParabolic.Space n → X}
    (hf : MemLp f 1 volume) :
    Tendsto (fun s : PParabolic.Space n => eLpNorm (fun t => f (t-s)-f t) 1 volume)
      (𝓝 0) (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hc : Continuous (fun s : PParabolic.Space n =>
      edist ((DomAddAct.mk (-s) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f)) := by
    fun_prop
  have heq (s : PParabolic.Space n) :
      edist ((DomAddAct.mk (-s) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f) =
        eLpNorm (fun t => f (t-s)-f t) 1 volume := by
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    congr 1
    funext t
    simp only [Pi.sub_apply, vadd_eq_add, sub_eq_add_neg, add_comm (-s)]
  have hz : edist ((DomAddAct.mk (-(0 : PParabolic.Space n)) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f)
      (hf.toLp f) = 0 := by simp
  simpa only [hz, heq] using hc.tendsto (0 : PParabolic.Space n)

variable [NormedSpace ℝ X]

/-- Integrating a probability family cannot increase its uniform L1 bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_one_integral_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
    {F : A × B → X} (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t,s)) 1 μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t,s) ∂ν) 1 μ ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    ∫⁻ t, ‖∫ s, F (t,s) ∂ν‖ₑ ∂μ ≤ ∫⁻ t, ∫⁻ s, ‖F (t,s)‖ₑ ∂ν ∂μ :=
      lintegral_mono (fun _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ s, ∫⁻ t, ‖F (t,s)‖ₑ ∂μ ∂ν := lintegral_lintegral_swap hF.enorm
    _ ≤ ∫⁻ _s, C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC] with s hs
      simpa only [eLpNorm_one_eq_lintegral_enorm] using hs
    _ = C := by simp only [lintegral_const, measure_univ, mul_one]

private theorem normalized_kernel_probability {κ : PParabolic.Space n → ℝ}
    (hc : Continuous κ) (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s)
    (hi : ∫ s, κ s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (κ s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

private theorem integral_normalized_kernel {κ : PParabolic.Space n → ℝ}
    (hc : Continuous κ) (hn : ∀ s, 0 ≤ κ s) (g : PParabolic.Space n → X) :
    (∫ s, g s ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      ∫ s, κ s • g s := by
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

omit [NormedSpace ℝ X] in
private theorem translation_product_one {f : PParabolic.Space n → X} (hf : MemLp f 1 volume)
    (ν : Measure (PParabolic.Space n)) [SFinite ν] :
    AEStronglyMeasurable (fun z : PParabolic.Space n × PParabolic.Space n => f (z.1-z.2)) (volume.prod ν) :=
  hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
    (measurePreserving_sub_prod volume ν)

/-- A normalized nonnegative compact kernel contracts actual L1 data. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_convolution_le_l1 {f : PParabolic.Space n → X} (hf : MemLp f 1 volume)
    {κ : PParabolic.Space n → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (κ ⋆[lsmul ℝ ℝ, volume] f) 1 volume ≤ eLpNorm f 1 volume := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := Wiener.SpatialLpMollification.normalized_kernel_probability hc hs hn hi
  have hb := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_one_integral_le (Wiener.SpatialLpMollification.translation_product_one hf ν)
    (C := eLpNorm f 1 volume) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_sub_right volume s)).le)
  dsimp only [ν] at hb
  change eLpNorm (fun t => ∫ s, κ s • f (t-s)) 1 volume ≤ _
  simpa only [Wiener.SpatialLpMollification.integral_normalized_kernel hc hn] using hb

private theorem memLp_convolution_l1 {f : PParabolic.Space n → X} (hf : MemLp f 1 volume)
    {κ : PParabolic.Space n → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (κ ⋆[lsmul ℝ ℝ, volume] f) 1 volume := by
  constructor
  · let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
    have : IsProbabilityMeasure ν := normalized_kernel_probability hc hs hn hi
    have hm := (translation_product_one hf ν).integral_prod_right'
    dsimp only [ν] at hm
    change AEStronglyMeasurable (fun t => ∫ s, κ s • f (t-s)) volume
    simpa only [integral_normalized_kernel hc hn] using hm
  · exact (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_convolution_le_l1 hf hc hs hn hi).trans_lt hf.eLpNorm_lt_top

variable [CompleteSpace X]

private theorem convolution_sub_as_probability_integral {f : PParabolic.Space n → X}
    (hf : MemLp f 1 volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1)
    (t : PParabolic.Space n) :
    (∫ s, (f (t-s)-f t) ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      (κ ⋆[lsmul ℝ ℝ, volume] f) t-f t := by
  rw [integral_normalized_kernel hc hn]
  simp_rw [smul_sub]
  have hex : Integrable (fun s => κ s • f (t-s)) volume :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc
      (memLp_one_iff_integrable.mp hf).locallyIntegrable t
  rw [integral_sub hex ((hc.integrable_of_hasCompactSupport hs).smul_const (f t)),
    integral_smul_const, hi, one_smul]
  rfl

private theorem convolution_sub_bound_one {f : PParabolic.Space n → X} (hf : MemLp f 1 volume)
    {κ : PParabolic.Space n → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) {C : ℝ≥0∞}
    (hC : ∀ s, κ s ≠ 0 → eLpNorm (fun t => f (t-s)-f t) 1 volume ≤ C) :
    eLpNorm (fun t => (κ ⋆[lsmul ℝ ℝ, volume] f) t-f t) 1 volume ≤ C := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := normalized_kernel_probability hc hs hn hi
  have hprod := (translation_product_one hf ν).sub hf.aestronglyMeasurable.comp_fst
  have hb := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_one_integral_le hprod (C := C) ?_
  · dsimp only [ν] at hb
    simpa only [Pi.sub_apply, convolution_sub_as_probability_integral hf hc hs hn hi] using hb
  · apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs' =>
      hC s (fun hz => hs' (by simp only [hz, ENNReal.ofReal_zero]))

/-- Shrinking compact normalized kernels converge on every global L1 profile. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub_l1 {ι : Type*} {l : Filter ι}
    {f : PParabolic.Space n → X} (hf : MemLp f 1 volume)
    {κ : ι → PParabolic.Space n → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → ‖s‖ ≤ r i) :
    Tendsto (fun i => eLpNorm (fun t => (κ i ⋆[lsmul ℝ ℝ, volume] f) t-f t)
      1 volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ht := (Wiener.SpatialLpMollification.tendsto_eLpNorm_translate_sub_l1 hf).eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 ht
  have hw : ∀ᶠ i in l, r i < δ := hr.eventually (gt_mem_nhds hδ)
  filter_upwards [hw] with i hwi
  exact Wiener.SpatialLpMollification.convolution_sub_bound_one hf (hc i) (hs i) (hn i) (hi i) fun s hsi =>
    (hd (by simpa only [Metric.mem_ball, dist_zero_right] using
      (hκr i s hsi).trans_lt hwi)).le

private theorem tendsto_eLpNorm_smooth_sub_l1 {f : PParabolic.Space n → X} (hf : MemLp f 1 volume) :
    Tendsto (fun k => eLpNorm (fun t => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t) 1 volume)
      atTop (𝓝 0) := by
  exact PParabolic.FunctionSpaces.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub_l1 hf
    (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).continuous)
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    (fun k _ => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))

omit [CompleteSpace X] in
/-- Endpoint smoothing preserves genuine global L1 membership. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 {f : PParabolic.Space n → X} (hf : MemLp f 1 volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    MemLp (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) 1 volume :=
  Wiener.SpatialLpMollification.memLp_convolution_l1 hf (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r) (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r) (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r)

/-- The real integral of the actual error norm tends to zero. -/
private theorem tendsto_integral_norm_smooth_sub_l1 {f : PParabolic.Space n → X}
    (hf : MemLp f 1 volume) :
    Tendsto (fun k => ∫ t, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t‖)
      atTop (𝓝 0) := by
  have heq (k : ℕ) : (∫ t, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t‖) =
      (eLpNorm (fun t => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t) 1 volume).toReal := by
    have hm : AEStronglyMeasurable
        (fun t => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t) volume :=
      ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hf (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).sub hf).aestronglyMeasurable
    rw [integral_norm_eq_lintegral_enorm hm, eLpNorm_one_eq_lintegral_enorm]
  simp_rw [heq]
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp
    (tendsto_eLpNorm_smooth_sub_l1 hf)
  simpa only [ENNReal.toReal_zero] using! ht

/-- Restricting the value error to any domain preserves convergence. -/
private theorem tendsto_eLpNorm_smooth_sub_restrict_l1 {f : PParabolic.Space n → X}
    (hf : MemLp f 1 volume) (D : Set (PParabolic.Space n)) :
    Tendsto (fun k => eLpNorm (fun t => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f t-f t)
      1 (volume.restrict D)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_smooth_sub_l1 hf) (fun _ => zero_le)
  intro k
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Wiener.SpatialLpMollification

namespace Wiener

/-- Actual global integrability is preserved by a positive affine change of argument. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integrable_affine_comp {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    {f : PParabolic.Space n → X} (hf : Integrable f volume) (b : PParabolic.Space n) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => f (b+a • x)) volume := by
  have hs : Integrable (fun z => f (b+z)) volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (measurePreserving_add_left volume b))
  exact hs.comp_smul ha.ne'

/-- Uniform L1 perturbation bound for inward affine argument contraction. -/
private theorem integral_norm_ball_contraction_error_le {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] (x₀ : PParabolic.Space n) (R : ℝ) {a : ℝ}
    (ha : (1:ℝ)/2 ≤ a) {f g : PParabolic.Space n → X}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖f (x₀+a • (x-x₀))-f x‖) ≤
      ((2:ℝ)^n+1) * (∫ z, ‖f z-g z‖) +
        ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖g (x₀+a • (x-x₀))-g x‖ := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let A : PParabolic.Space n → PParabolic.Space n := fun x => x₀+a • (x-x₀)
  let b : PParabolic.Space n := (1-a) • x₀
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have heq (x : PParabolic.Space n) : b+a • x = A x := by
    ext i
    change (1-a)*x₀ i+a*x i = x₀ i+a*(x i-x₀ i)
    ring
  have hfa : Integrable (fun x => f (A x)) volume := by
    simpa only [heq] using PParabolic.FunctionSpaces.Internal.integrable_affine_comp hf b ha0
  have hga : Integrable (fun x => g (A x)) volume := by
    simpa only [heq] using PParabolic.FunctionSpaces.Internal.integrable_affine_comp hg b ha0
  have hH : Integrable (fun z => ‖f z-g z‖) volume := (hf.sub hg).norm
  have hE : IntegrableOn (fun x => ‖f (A x)-g (A x)‖) B := (hfa.sub hga).norm.restrict
  have hM : IntegrableOn (fun x => ‖g (A x)-g x‖) B := (hga.sub hg).norm.restrict
  have hN : IntegrableOn (fun x => ‖f x-g x‖) B := hH.restrict
  have hp (x : PParabolic.Space n) : ‖f (A x)-f x‖ ≤
      (‖f (A x)-g (A x)‖+‖g (A x)-g x‖)+‖f x-g x‖ := by
    have hv : f (A x)-f x = (f (A x)-g (A x))+(g (A x)-g x)+(g x-f x) := by abel
    rw [hv]
    have h1 := norm_add_le ((f (A x)-g (A x))+(g (A x)-g x)) (g x-f x)
    have h2 := norm_add_le (f (A x)-g (A x)) (g (A x)-g x)
    rw [norm_sub_rev (g x) (f x)] at h1
    linarith only [h1, h2]
  have hi := integral_mono (hfa.sub hf).norm.restrict ((hE.add hM).add hN) hp
  change (∫ x in B, ‖f (A x)-f x‖) ≤
    ∫ x in B, (‖f (A x)-g (A x)‖+‖g (A x)-g x‖)+‖f x-g x‖ at hi
  rw [integral_add (f := fun x => ‖f (A x)-g (A x)‖+‖g (A x)-g x‖)
    (g := fun x => ‖f x-g x‖) (hE.add hM) hN,
    integral_add (f := fun x => ‖f (A x)-g (A x)‖)
      (g := fun x => ‖g (A x)-g x‖) hE hM] at hi
  have hfirst := PParabolic.FunctionSpaces.Internal.setIntegral_affine_smul_le_two_pow hH (fun z => norm_nonneg _) B b ha
  simp only [heq] at hfirst
  have hlast : (∫ x in B, ‖f x-g x‖) ≤ ∫ x, ‖f x-g x‖ :=
    setIntegral_le_integral hH (Filter.Eventually.of_forall fun x => norm_nonneg _)
  change (∫ x in B, ‖f (A x)-f x‖) ≤
    ((2:ℝ)^n+1) * (∫ z, ‖f z-g z‖) + ∫ x in B, ‖g (A x)-g x‖
  linarith only [hi, hfirst, hlast]

end Wiener

namespace Wiener

/-- Arbitrary global L1 profiles are continuous under inward dilation on a ball. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_ball_contraction_of_integrable {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) {f : PParabolic.Space n → X}
    (hf : Integrable f volume) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖f (x₀+a k • (x-x₀))-f x‖) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Filter.Eventually.of_forall fun k => hc.trans_le (integral_nonneg (fun x => norm_nonneg _))
  · intro ε hε
    let K : ℝ := (2:ℝ)^n+1
    have hK : 0 < K := by positivity
    have hεK : 0 < ε/(2*K) := div_pos hε (mul_pos (by norm_num) hK)
    have hfm : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
    have happ := Wiener.SpatialLpMollification.tendsto_integral_norm_smooth_sub_l1 hfm
    obtain ⟨j, hj⟩ := (happ.eventually (gt_mem_nhds hεK)).exists
    let g : PParabolic.Space n → X := PParabolic.Analysis.Internal.SpatialLpMollification.smooth
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f
    have hgj : Integrable g volume := memLp_one_iff_integrable.mp
      (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hfm (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j))
    have hgc : Continuous g :=
      ((PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)).contDiff_convolution_left
        (lsmul ℝ ℝ) (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)) hf.locallyIntegrable).continuous
    have hj' : (∫ z, ‖f z-g z‖) < ε/(2*K) := by
      simpa only [norm_sub_rev] using hj
    have herr : K*(∫ z, ‖f z-g z‖) < ε/2 := by
      have hh := mul_lt_mul_of_pos_left hj' hK
      have heq : K*(ε/(2*K)) = ε/2 := by field_simp
      rwa [heq] at hh
    have hmid := Wiener.tendsto_integral_norm_continuous_ball_contraction x₀ hR hgc
      (fun k => ⟨le_trans (by norm_num) (ha k).1, (ha k).2⟩) halim
    have hevent := hmid.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hevent] with k hk
    have hb := Wiener.integral_norm_ball_contraction_error_le x₀ R (ha k).1 hf hgj
    change (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖f (x₀+a k • (x-x₀))-f x‖) < ε
    change (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖f (x₀+a k • (x-x₀))-f x‖) ≤
      K*(∫ z, ‖f z-g z‖)+(∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖g (x₀+a k • (x-x₀))-g x‖) at hb
    linarith only [hb, herr, hk]

end Wiener

namespace Wiener

/-- Only local L1 data on the source ball are needed for inward dilation continuity. -/
private theorem tendsto_integral_norm_ball_contraction_of_integrableOn {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) {f : PParabolic.Space n → X}
    (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖f (x₀+a k • (x-x₀))-f x‖) atTop (𝓝 0) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hext : Integrable (B.indicator f) volume := (integrable_indicator_iff hBm).mpr hf
  have hh := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_ball_contraction_of_integrable x₀ hR hext ha halim
  have heq (k : ℕ) : (∫ x in B,
      ‖B.indicator f (x₀+a k • (x-x₀))-B.indicator f x‖) =
      ∫ x in B, ‖f (x₀+a k • (x-x₀))-f x‖ := by
    apply setIntegral_congr_fun hBm
    intro x hx
    have hmem := contraction_mem_same_ball x₀ x hR hx
      ⟨le_trans (by norm_num) (ha k).1, (ha k).2⟩
    change ‖B.indicator f (x₀+a k • (x-x₀))-B.indicator f x‖ = _
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
  exact hh.congr (fun k => heq k)

end Wiener

namespace Wiener

/-- The physical scalar factor in the dilated gradient also converges in L1. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_scaled_ball_contraction_of_integrable {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) {f : PParabolic.Space n → X}
    (hf : Integrable f volume) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖a k • f (x₀+a k • (x-x₀))-f x‖) atTop (𝓝 0) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  have hvalue := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_ball_contraction_of_integrable x₀ hR hf ha halim
  have hscale : Tendsto (fun k => ‖a k-1‖ * ∫ x in B, ‖f x‖) atTop (𝓝 (0:ℝ)) := by
    have hh := ((halim.sub_const 1).norm).mul
      (show Tendsto (fun _ : ℕ => ∫ x in B, ‖f x‖) atTop
        (𝓝 (∫ x in B, ‖f x‖)) from tendsto_const_nhds)
    simpa only [sub_self, norm_zero, zero_mul] using hh
  have hbound (k : ℕ) : (∫ x in B, ‖a k • f (x₀+a k • (x-x₀))-f x‖) ≤
      (∫ x in B, ‖f (x₀+a k • (x-x₀))-f x‖) + ‖a k-1‖ * ∫ x in B, ‖f x‖ := by
    let A : PParabolic.Space n → PParabolic.Space n := fun x => x₀+a k • (x-x₀)
    let b : PParabolic.Space n := (1-a k) • x₀
    have ha0 : 0 < a k := lt_of_lt_of_le (by norm_num) (ha k).1
    have heq (x : PParabolic.Space n) : b+a k • x = A x := by
      ext i
      change (1-a k)*x₀ i+a k*x i = x₀ i+a k*(x i-x₀ i)
      ring
    have hfa : Integrable (fun x => f (A x)) volume := by
      simpa only [heq] using PParabolic.FunctionSpaces.Internal.integrable_affine_comp hf b ha0
    have hp (x : PParabolic.Space n) : ‖a k • f (A x)-f x‖ ≤
        ‖f (A x)-f x‖+‖a k-1‖*‖f x‖ := by
      have hv : a k • f (A x)-f x =
          a k • (f (A x)-f x)+(a k-1) • f x := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [hv]
      have hh := norm_add_le (a k • (f (A x)-f x)) ((a k-1) • f x)
      simp only [norm_smul] at hh
      have hh' : ‖a k‖ * ‖f (A x)-f x‖ ≤ ‖f (A x)-f x‖ := by
        rw [Real.norm_eq_abs, abs_of_pos ha0]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha k).2
      linarith only [hh, hh']
    have hi := integral_mono (μ := volume.restrict B) ((hfa.smul (a k)).sub hf).norm.restrict
      (((hfa.sub hf).norm.restrict).add ((hf.norm.restrict).const_mul ‖a k-1‖)) hp
    change (∫ x in B, ‖a k • f (A x)-f x‖) ≤
      ∫ x in B, ‖f (A x)-f x‖+‖a k-1‖*‖f x‖ at hi
    rw [integral_add (f := fun x => ‖f (A x)-f x‖)
      (g := fun x => ‖a k-1‖*‖f x‖) (hfa.sub hf).norm.restrict
      ((hf.norm.restrict).const_mul ‖a k-1‖), integral_const_mul] at hi
    exact hi
  have hsum := hvalue.add hscale
  have hz : Tendsto (fun k => (∫ x in B, ‖f (x₀+a k • (x-x₀))-f x‖) +
      ‖a k-1‖*(∫ x in B, ‖f x‖)) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_add] using hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun k => integral_nonneg (fun x => norm_nonneg _)) hbound

/-- The same scaled convergence holds for the original local L1 field on the ball. -/
private theorem tendsto_integral_norm_scaled_ball_contraction_of_integrableOn {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) {f : PParabolic.Space n → X}
    (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖a k • f (x₀+a k • (x-x₀))-f x‖) atTop (𝓝 0) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hext : Integrable (B.indicator f) volume := (integrable_indicator_iff hBm).mpr hf
  have hh := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_scaled_ball_contraction_of_integrable x₀ hR hext ha halim
  apply hh.congr
  intro k
  apply setIntegral_congr_fun hBm
  intro x hx
  have hmem := contraction_mem_same_ball x₀ x hR hx
    ⟨le_trans (by norm_num) (ha k).1, (ha k).2⟩
  change ‖a k • B.indicator f (x₀+a k • (x-x₀))-B.indicator f x‖ = _
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]

end Wiener

namespace Wiener

/-- The actual W11 value and coordinate-gradient errors of dilation vanish together. -/
private theorem tendsto_w11_ball_contraction_error {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Set.Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖u (x₀+a k • (x-x₀))-u x‖) +
        (∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
          ‖a k*u.grad (x₀+a k • (x-x₀)) i-u.grad x i‖)) atTop (𝓝 (0:ℝ)) := by
  have hv := tendsto_integral_norm_ball_contraction_of_integrableOn x₀ hR
    (memLp_one_iff_integrable.mp u.memLp) ha halim
  have hg (i : Fin n) := tendsto_integral_norm_scaled_ball_contraction_of_integrableOn
    x₀ hR (memLp_one_iff_integrable.mp (u.gradMemLp i)) ha halim
  have hs : Tendsto (fun k => ∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖a k*u.grad (x₀+a k • (x-x₀)) i-u.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [smul_eq_mul, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hg i)
  simpa only [zero_add] using hv.add hs

end Wiener

namespace Wiener

/-- A positive translated dilation transports the literal distributional gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.weakGradient_affine_smul {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (b : PParabolic.Space n) {a : ℝ} (ha : 0 < a) :
    PParabolic.FunctionSpaces.HasWeakGradientOn ((fun x => b+a • x) ⁻¹' D)
      (fun x => u (b+a • x)) (fun x => a • g (b+a • x)) := by
  intro i φ hφ hc hs
  let J : PParabolic.Space n ≃ₜ PParabolic.Space n := (Homeomorph.subRight b).trans
    (Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha.ne')))
  let ψ : PParabolic.Space n → ℝ := fun y => φ (a⁻¹ • (y-b))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hcinner : ContDiff ℝ (⊤ : ℕ∞) (fun y : PParabolic.Space n => a⁻¹ • (y-b)) := by
      fun_prop
    exact hφ.comp hcinner
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph J
  have hcancel (y : PParabolic.Space n) : b+a • (a⁻¹ • (y-b)) = y := by
    rw [← mul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
  have hinv (x : PParabolic.Space n) : a⁻¹ • (b+a • x-b) = x := by
    rw [add_sub_cancel_left, ← mul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hsψ : tsupport ψ ⊆ D := by
    rw [show ψ = φ ∘ J from rfl, tsupport_comp_eq_preimage]
    intro y hy
    have hh := hs hy
    change b+a • (a⁻¹ • (y-b)) ∈ D at hh
    simpa only [hcancel] using hh
  have hdψ (y : PParabolic.Space n) : fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i) =
      a⁻¹ * fderiv ℝ φ (a⁻¹ • (y-b)) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hin : HasFDerivAt (fun z : PParabolic.Space n => a⁻¹ • (z-b))
        (a⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) y := by
      simpa only [sub_zero] using!
        ((hasFDerivAt_id y).sub_const b).const_smul a⁻¹
    have hout := (hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      (x := a⁻¹ • (y-b))
    have hh : HasFDerivAt ψ
        ((fderiv ℝ φ (a⁻¹ • (y-b))).comp
          (a⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n))) y := hout.comp y hin
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hp : ψ ∘ (fun x => b+a • x) = φ := by
    funext x
    exact congrArg φ (hinv x)
  have hl := Wiener.setIntegral_affine_preimage hD
    (fun y => u y * fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) b ha
  have hr := Wiener.setIntegral_affine_preimage hD (fun y => g y i * ψ y) b ha
  have hwψ := hw i ψ hψ hcψ hsψ
  have hdir (x : PParabolic.Space n) : fderiv ℝ ψ (b+a • x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
      a⁻¹ * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by rw [hdψ, hinv]
  simp only [hdir] at hl
  have htest (x : PParabolic.Space n) : ψ (b+a • x) = φ x := congrFun hp x
  simp only [htest] at hr
  have hl' : (∫ x in (fun x => b+a • x) ⁻¹' D,
      u (b+a • x) * (a⁻¹ * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) =
      a⁻¹ * ∫ x in (fun x => b+a • x) ⁻¹' D,
        u (b+a • x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [hl', hwψ, mul_neg, ← hr] at hl
  have hmul := congrArg (fun z : ℝ => a*z) hl
  simp only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_neg] at hmul
  rw [hmul]
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change a * (g (b+a • x) i * φ x) = (a * g (b+a • x) i) * φ x
    ring

end Wiener

namespace Wiener

/-- Dilation preserves actual integrability on the whole inverse-image domain. -/
private theorem integrableOn_affine_preimage {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) {f : PParabolic.Space n → ℝ} (hf : IntegrableOn f D)
    (b : PParabolic.Space n) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => f (b+a • x)) ((fun x => b+a • x) ⁻¹' D) := by
  have hext : Integrable (D.indicator f) volume := (integrable_indicator_iff hD).mpr hf
  have hs : Integrable (fun z => D.indicator f (b+z)) volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hext).comp_measurePreserving
      (measurePreserving_add_left volume b))
  have hd : Integrable (fun x => D.indicator f (b+a • x)) volume := hs.comp_smul ha.ne'
  have hc : Continuous (fun x : PParabolic.Space n => b+a • x) := by fun_prop
  apply (integrable_indicator_iff (hD.preimage hc.measurable)).mp
  exact hd

/-- The transported representative and gradient form a genuine endpoint Sobolev witness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w11_affine_smul {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) (u : PParabolic.FunctionSpaces.W1pFunction D 1) (b : PParabolic.Space n)
    {a : ℝ} (ha : 0 < a) :
    ∃ v : PParabolic.FunctionSpaces.W1pFunction ((fun x => b+a • x) ⁻¹' D) 1,
      v.toFun = (fun x => u (b+a • x)) ∧ v.grad = (fun x => a • u.grad (b+a • x)) := by
  have hv : PParabolic.FunctionSpaces.Internal.MemLpOn ((fun x => b+a • x) ⁻¹' D) 1 (fun x => u (b+a • x)) :=
    memLp_one_iff_integrable.mpr
      (Wiener.integrableOn_affine_preimage hD (memLp_one_iff_integrable.mp u.memLp) b ha)
  have hg : PParabolic.FunctionSpaces.Internal.GradMemLpOn ((fun x => b+a • x) ⁻¹' D) 1
      (fun x => a • u.grad (b+a • x)) := by
    intro i
    apply memLp_one_iff_integrable.mpr
    exact (Wiener.integrableOn_affine_preimage hD
      (memLp_one_iff_integrable.mp (u.gradMemLp i)) b ha).const_mul a
  refine ⟨{ toFun := fun x => u (b+a • x)
            grad := fun x => a • u.grad (b+a • x)
            memLp := hv
            gradMemLp := hg
            hasWeakGradient := PParabolic.FunctionSpaces.Internal.weakGradient_affine_smul hD u.hasWeakGradient b ha }, rfl, rfl⟩

end Wiener

namespace Wiener

/-- The dilation witness has precisely the enlarged ball domain needed for density. -/
private theorem exists_w11_ball_contraction {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) {a : ℝ} (ha : 0 < a) :
    ∃ v : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ (R/a)),
      v.toFun = (fun x => u (x₀+a • (x-x₀))) ∧
      v.grad = (fun x => a • u.grad (x₀+a • (x-x₀))) := by
  let b : PParabolic.Space n := (1-a) • x₀
  have heq (x : PParabolic.Space n) : b+a • x = x₀+a • (x-x₀) := by
    ext i
    change (1-a)*x₀ i+a*x i = x₀ i+a*(x i-x₀ i)
    ring
  have hpre : ((fun x : PParabolic.Space n => b+a • x) ⁻¹' PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) =
      PParabolic.FunctionSpaces.Internal.poincareBall x₀ (R/a) := by
    ext x
    change (‖PParabolic.HilbertVec.ofVec (b+a • x-x₀)‖ < R ↔
      ‖PParabolic.HilbertVec.ofVec (x-x₀)‖ < R/a)
    have hvec : b+a • x-x₀ = a • (x-x₀) := by rw [heq]; abel
    rw [hvec]
    change (‖a • PParabolic.HilbertVec.ofVec (x-x₀)‖ < R ↔
      ‖PParabolic.HilbertVec.ofVec (x-x₀)‖ < R/a)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
  have hh := PParabolic.FunctionSpaces.Internal.exists_w11_affine_smul (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet u b ha
  rw [hpre] at hh
  simpa only [heq] using hh

end Wiener

namespace Wiener

/-- Closure points of the literal ball satisfy the non-strict Euclidean norm bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.norm_le_of_mem_closure_poincareBall {n : ℕ} (x₀ x : PParabolic.Space n) (R : ℝ)
    (hx : x ∈ closure (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) : ‖PParabolic.HilbertVec.ofVec (x-x₀)‖ ≤ R := by
  have hc : IsClosed {y : PParabolic.Space n | ‖PParabolic.HilbertVec.ofVec (y-x₀)‖ ≤ R} :=
    isClosed_le (((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_id.sub continuous_const)).norm) continuous_const
  have hs : PParabolic.FunctionSpaces.Internal.poincareBall x₀ R ⊆ {y : PParabolic.Space n | ‖PParabolic.HilbertVec.ofVec (y-x₀)‖ ≤ R} := by
    intro y hy
    change ‖PParabolic.HilbertVec.ofVec (y-x₀)‖ ≤ R
    exact le_of_lt hy
  exact closure_minimal hs hc hx

/-- A max-norm mollifier collar fits uniformly inside a larger Euclidean ball. -/
private theorem mollifier_collar_in_larger_poincareBall {n : ℕ} (x₀ x y : PParabolic.Space n)
    {R S r : ℝ} (hr : 0 ≤ r)
    (hgap : (‖PParabolic.HilbertVec.ofVecL n‖+1)*r < S-R)
    (hx : x ∈ closure (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) (hy : ‖x-y‖ ≤ r) :
    y ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ S := by
  have hnormx := PParabolic.FunctionSpaces.Internal.norm_le_of_mem_closure_poincareBall x₀ x R hx
  have hnormyx : ‖PParabolic.HilbertVec.ofVec (y-x)‖ ≤ ‖PParabolic.HilbertVec.ofVecL n‖*r := by
    have hh := (PParabolic.HilbertVec.ofVecL n).le_opNorm (y-x)
    change ‖PParabolic.HilbertVec.ofVec (y-x)‖ ≤ _ at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_sub_rev] using hy) (norm_nonneg _))
  have heq : PParabolic.HilbertVec.ofVec (y-x₀) =
      PParabolic.HilbertVec.ofVec (y-x)+PParabolic.HilbertVec.ofVec (x-x₀) := by
    apply PiLp.ext
    intro i
    change y i-x₀ i = (y i-x i)+(x i-x₀ i)
    ring
  change ‖PParabolic.HilbertVec.ofVec (y-x₀)‖ < S
  rw [heq]
  have hh := norm_add_le (PParabolic.HilbertVec.ofVec (y-x)) (PParabolic.HilbertVec.ofVec (x-x₀))
  have hprod : ‖PParabolic.HilbertVec.ofVecL n‖*r ≤ (‖PParabolic.HilbertVec.ofVecL n‖+1)*r := by
    nlinarith only [hr]
  linarith only [hh, hnormyx, hnormx, hprod, hgap]

/-- The mollifier radii eventually give a collar around the whole closed ball. -/
private theorem eventually_mollifier_collar_in_larger_poincareBall {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ closure (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R), ∀ y : PParabolic.Space n,
      ‖x-y‖ ≤ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val → y ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ S := by
  have ht : Tendsto (fun k => (‖PParabolic.HilbertVec.ofVecL n‖+1)*
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using
      (show Tendsto (fun _ : ℕ => ‖PParabolic.HilbertVec.ofVecL n‖+1) atTop
        (𝓝 (‖PParabolic.HilbertVec.ofVecL n‖+1)) from tendsto_const_nhds).mul
          PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
  have hh := ht.eventually (gt_mem_nhds (sub_pos.mpr hRS))
  filter_upwards [hh] with k hk
  intro x hx y hy
  exact mollifier_collar_in_larger_poincareBall x₀ x y
    (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property.le hk hx hy

end Wiener

namespace Wiener

/-- The mollifier convolution is smooth for endpoint L1 data. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.contDiff_smooth_of_integrable {n : ℕ} {u : PParabolic.Space n → ℝ}
    (hu : Integrable u volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u) :=
  (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r).contDiff_convolution_left
    (lsmul ℝ ℝ) (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r) hu.locallyIntegrable

/-- Interior mollification of a W11 witness differentiates to its physical gradient.
The zero extension is used only inside convolution, with a full support collar. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.fderiv_smooth_indicator_w11 {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) (u : PParabolic.FunctionSpaces.W1pFunction D 1)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (a : PParabolic.Space n)
    (hcollar : ∀ y : PParabolic.Space n, ‖a-y‖ ≤ r.val → y ∈ D) (i : Fin n) :
    fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (D.indicator u.toFun)) a (PParabolic.FunctionSpaces.Internal.basisVec i) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (D.indicator (fun y => u.grad y i)) a := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r
  have hcκ : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hu : Integrable (D.indicator u.toFun) volume :=
    (integrable_indicator_iff hD).mpr (memLp_one_iff_integrable.mp u.memLp)
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    rfl
  have hsmooth : PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (D.indicator u.toFun) =
      (D.indicator u.toFun) ⋆[lsmul ℝ ℝ, volume] κ := by
    rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, hflip]
  have hd := hcκ.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable
    (hκ.of_le (by norm_num)) a
  rw [hsmooth, hd.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hu.locallyIntegrable
    (hcκ.fderiv ℝ) (hκ.continuous_fderiv (by norm_num))]
  let φ : PParabolic.Space n → ℝ := fun y => κ (a-y)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := hcκ.comp_homeomorph (Homeomorph.subLeft a)
  have hsφ : tsupport φ ⊆ D := by
    intro y hy
    apply hcollar y
    have hh : tsupport φ ⊆ {y | ‖a-y‖ ≤ r.val} := by
      apply closure_minimal
      · intro z hz
        exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz
      · exact isClosed_le (continuous_const.sub continuous_id).norm continuous_const
    exact hh hy
  have hdφ (y : PParabolic.Space n) : fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i) =
      -fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hin : HasFDerivAt (fun z : PParabolic.Space n => a-z)
        (-(ContinuousLinearMap.id ℝ (PParabolic.Space n))) y := by
      simpa only [sub_eq_add_neg, zero_add] using!
        (hasFDerivAt_const a y).sub (hasFDerivAt_id y)
    have hh := ((hκ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp y hin
    change HasFDerivAt φ _ y at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      map_neg]
  have hw := u.hasWeakGradient i φ hφ hcφ hsφ
  simp only [hdφ, mul_neg, integral_neg, neg_inj] at hw
  change (∫ y, D.indicator u.toFun y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  have hl : (fun y => D.indicator u.toFun y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun y => u.toFun y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    by
      funext y
      exact (Set.indicator_mul_left D u.toFun
        (fun y => fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i))).symm
  rw [hl, integral_indicator hD, hw]
  rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, hflip]
  change (∫ y in D, u.grad y i * κ (a-y)) =
    ∫ y, D.indicator (fun y => u.grad y i) y * κ (a-y)
  rw [← integral_indicator hD]
  congr 1
  funext y
  exact Set.indicator_mul_left D (fun y => u.grad y i) (fun y => κ (a-y))

end Wiener

namespace Wiener

/-- Restricting the real integrated mollifier error preserves endpoint convergence. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : PParabolic.Space n → X} (hf : MemLp f 1 volume) (D : Set (PParabolic.Space n)) :
    Tendsto (fun k => ∫ x in D,
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f x-f x‖)
      atTop (𝓝 0) := by
  have ht := Wiener.SpatialLpMollification.tendsto_integral_norm_smooth_sub_l1 hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => integral_nonneg (fun x => norm_nonneg _))
  intro k
  have hi := memLp_one_iff_integrable.mp
    ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hf (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).sub hf)
  exact setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun x => norm_nonneg _)

/-- A W11 witness on a larger ball has smooth approximants on the smaller closed-ball collar. -/
private theorem exists_smooth_approximation_on_smaller_ball {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) (u : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ S)) :
    ∃ F : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (F k)) ∧
      Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖F k x-u x‖) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
        ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 0) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let D := PParabolic.FunctionSpaces.Internal.poincareBall x₀ S
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hDm : MeasurableSet D := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ S).measurableSet
  have hsub : B ⊆ D := fun x hx => lt_trans hx hRS
  let f := D.indicator u.toFun
  have hf : MemLp f 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp u.memLp))
  let F : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    exact PParabolic.FunctionSpaces.Internal.contDiff_smooth_of_integrable (memLp_one_iff_integrable.mp hf)
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  · have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hf B
    apply ht.congr
    intro k
    apply setIntegral_congr_fun hBm
    intro x hx
    change ‖F k x-D.indicator u.toFun x‖ = ‖F k x-u x‖
    rw [Set.indicator_of_mem (hsub hx)]
  · intro i
    let g := D.indicator (fun x => u.grad x i)
    have hg : MemLp g 1 volume := memLp_one_iff_integrable.mpr
      ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp (u.gradMemLp i)))
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hg B
    apply ht.congr'
    have hc := eventually_mollifier_collar_in_larger_poincareBall x₀ hRS
    filter_upwards [hc] with k hk
    apply setIntegral_congr_fun hBm
    intro x hx
    have hd := PParabolic.FunctionSpaces.Internal.fderiv_smooth_indicator_w11 hDm u
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) x
      (fun y hy => hk x (subset_closure hx) y hy) i
    change ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) g x-
      D.indicator (fun y => u.grad y i) x‖ = ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖
    rw [Set.indicator_of_mem (hsub hx)]
    rw [← hd]

end Wiener

namespace Wiener

/-- A single smooth approximant makes the value and all coordinate errors small together. -/
private theorem exists_smooth_approximation_on_smaller_ball_error_lt {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) (u : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := by
  obtain ⟨F, hF, hv, hg⟩ := exists_smooth_approximation_on_smaller_ball x₀ hRS u
  have hs : Tendsto (fun k => ∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hg i)
  have hh : Tendsto (fun k => (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖F k x-u x‖)+
      (∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
        ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖)) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_add] using hv.add hs
  obtain ⟨k, hk⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  exact ⟨F k, hF k, hk⟩

end Wiener

namespace Wiener

/-- Continuous profiles are genuinely integrable on the bounded Euclidean ball. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    {f : PParabolic.Space n → ℝ} (hf : Continuous f) : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) := by
  have hc : IsCompact (closure (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x₀ R).closure
  exact (hf.continuousOn.integrableOn_compact hc).mono_set subset_closure

/-- The integrated triangle inequality on actual L1 representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, ‖f x-h x‖ ∂μ) ≤ (∫ x, ‖f x-g x‖ ∂μ)+(∫ x, ‖g x-h x‖ ∂μ) := by
  have hp (x : α) : ‖f x-h x‖ ≤ ‖f x-g x‖+‖g x-h x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (f x-g x) (g x-h x)
  have hi := integral_mono (hf.sub hh).norm ((hf.sub hg).norm.add (hg.sub hh).norm) hp
  change (∫ x, ‖f x-h x‖ ∂μ) ≤ ∫ x, ‖f x-g x‖+‖g x-h x‖ ∂μ at hi
  rwa [integral_add (f := fun x => ‖f x-g x‖) (g := fun x => ‖g x-h x‖)
    (hf.sub hg).norm (hg.sub hh).norm] at hi

/-- Endpoint smooth density on the full ball, with no trace condition on the W11 witness. -/
private theorem exists_smooth_w11_ball_approximation_error_lt {n : ℕ} (x₀ : PParabolic.Space n)
    {R : ℝ} (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := by
  let a : ℕ → ℝ := fun k => 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val
  have ha (k : ℕ) : a k ∈ Set.Icc ((1:ℝ)/2) 1 := by
    have hk : (2:ℝ) ≤ ((k+1:ℕ):ℝ)+1 := by
      exact_mod_cast (show (2:ℕ) ≤ k+1+1 from by omega)
    have hrad : (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ (1:ℝ)/2 := by
      change 1/(((k+1:ℕ):ℝ)+1) ≤ 1/2
      exact one_div_le_one_div_of_le (by norm_num) hk
    have hpos := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change (1:ℝ)/2 ≤ 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ∧
      1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ 1
    constructor <;> linarith only [hrad, hpos]
  have ha1 (k : ℕ) : a k < 1 := by
    have hh := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val < 1
    linarith only [hh]
  have halim : Tendsto a atTop (𝓝 1) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.comp (tendsto_add_atTop_nat 1)
    have hh := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub ht
    simpa only [sub_zero, Function.comp_def, a] using! hh
  have hd := tendsto_w11_ball_contraction_error x₀ hR u ha halim
  obtain ⟨k, hk⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  have ha0 : 0 < a k := lt_of_lt_of_le (by norm_num) (ha k).1
  obtain ⟨v, hv, hgv⟩ := exists_w11_ball_contraction x₀ R u ha0
  have hRS : R < R/(a k) := sub_pos.mp (PParabolic.FunctionSpaces.Internal.dilation_buffer_pos hR ha0 (ha1 k))
  have hsub : PParabolic.FunctionSpaces.Internal.poincareBall x₀ R ⊆ PParabolic.FunctionSpaces.Internal.poincareBall x₀ (R/(a k)) := fun x hx => lt_trans hx hRS
  have hvx (x : PParabolic.Space n) : v x = u (x₀+a k • (x-x₀)) := congrFun hv x
  have hgx (x : PParabolic.Space n) (i : Fin n) : v.grad x i = a k*u.grad (x₀+a k • (x-x₀)) i := by
    exact congrFun (congrFun hgv x) i
  have hdu : (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖v x-u x‖)+
      (∑ i : Fin n, ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖v.grad x i-u.grad x i‖) < ε/2 := by
    simpa only [hvx, hgx] using hk
  obtain ⟨f, hfs, hfv⟩ := exists_smooth_approximation_on_smaller_ball_error_lt x₀ hRS v
    (half_pos hε)
  have hfi := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R hfs.continuous
  have hvi : IntegrableOn v.toFun (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp v.memLp) hsub
  have hui := memLp_one_iff_integrable.mp u.memLp
  have hval := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle hfi hvi hui
  have hgrad (i : Fin n) : (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
      ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) ≤
      (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-v.grad x i‖)+
        (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖v.grad x i-u.grad x i‖) := by
    have hdf : Continuous (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (hfs.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle (PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R hdf)
      (IntegrableOn.mono_set (memLp_one_iff_integrable.mp (v.gradMemLp i)) hsub)
      (memLp_one_iff_integrable.mp (u.gradMemLp i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgrad i)
  rw [Finset.sum_add_distrib] at hs
  refine ⟨f, hfs, ?_⟩
  linarith only [hval, hs, hdu, hfv]

end Wiener

namespace Wiener

/-- The restricted second-half segment integral has only a dimensional Jacobian loss. -/
private theorem setIntegral_segment_second_half_le {n : ℕ} (x₀ : PParabolic.Space n) {R t : ℝ}
    {G : PParabolic.Space n → ℝ} (hG : IntegrableOn G (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    (hGn : ∀ z ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, 0 ≤ G z) (x : PParabolic.Space n)
    (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (ht : t ∈ Set.Icc ((1:ℝ)/2) 1) :
    (∫ y in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, G (AffineMap.lineMap x y t)) ≤
      (2:ℝ)^n * ∫ z in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, G z := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hext : Integrable (B.indicator G) volume := (integrable_indicator_iff hBm).mpr hG
  have hn : ∀ z, 0 ≤ B.indicator G z := by
    intro z
    by_cases hz : z ∈ B
    · simpa only [Set.indicator_of_mem hz] using hGn z hz
    · simp only [Set.indicator_of_notMem hz, le_refl]
  have hh := PParabolic.FunctionSpaces.Internal.setIntegral_affine_smul_le_two_pow hext hn B ((1-t) • x) ht.1
  have heq : (∫ y in B, G (AffineMap.lineMap x y t)) =
      ∫ y in B, B.indicator G ((1-t) • x+t • y) := by
    apply setIntegral_congr_fun hBm
    intro y hy
    have hmem : AffineMap.lineMap x y t ∈ B :=
      lineMap_mem_poincareBall x₀ x y hx hy ⟨by linarith only [ht.1], ht.2⟩
    change G (AffineMap.lineMap x y t) = B.indicator G ((1-t) • x+t • y)
    rw [← AffineMap.lineMap_apply_module]
    exact (Set.indicator_of_mem hmem G).symm
  rw [heq]
  rw [integral_indicator hBm] at hh
  exact hh

end Wiener

namespace Wiener

/-- A continuous profile has a continuous half-segment average in both endpoints. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.continuous_segment_half_average {n : ℕ} {G : PParabolic.Space n → ℝ} (hG : Continuous G) :
    Continuous (fun p : PParabolic.Space n × PParabolic.Space n =>
      ∫ t in Set.Icc ((1:ℝ)/2) 1, G (AffineMap.lineMap p.1 p.2 t)) := by
  apply continuous_parametric_integral_of_continuous (s := Set.Icc ((1:ℝ)/2) 1) ?_ isCompact_Icc
  change Continuous (fun p : (PParabolic.Space n × PParabolic.Space n) × ℝ =>
    G (AffineMap.lineMap p.1.1 p.1.2 p.2))
  simp_rw [AffineMap.lineMap_apply_module]
  fun_prop

/-- Continuous profiles are genuinely integrable on a pair of the bounded balls. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integrableOn_continuous_pair_poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    {H : PParabolic.Space n × PParabolic.Space n → ℝ} (hH : Continuous H) :
    IntegrableOn H (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R ×ˢ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (volume.prod volume) := by
  have hc : IsCompact (closure (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x₀ R).closure
  exact IntegrableOn.mono_set (hH.continuousOn.integrableOn_compact (hc.prod hc))
    (Set.prod_mono subset_closure subset_closure)

/-- Fubini and the affine Jacobian bound control one half of the averaged segment. -/
private theorem integral_segment_half_average_le {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    {G : PParabolic.Space n → ℝ} (hG : Continuous G) (hGn : ∀ z, 0 ≤ G z)
    (x : PParabolic.Space n) (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :
    (∫ y in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ∫ t in Set.Icc ((1:ℝ)/2) 1,
      G (AffineMap.lineMap x y t)) ≤
      (1/2:ℝ) * ((2:ℝ)^n * ∫ z in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, G z) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let I := Set.Icc ((1:ℝ)/2) 1
  have hBc : IsCompact (closure B) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x₀ R).closure
  have hcont : Continuous (fun p : PParabolic.Space n × ℝ => G (AffineMap.lineMap x p.1 p.2)) := by
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  have hi : IntegrableOn (fun p : PParabolic.Space n × ℝ => G (AffineMap.lineMap x p.1 p.2))
      (B ×ˢ I) (volume.prod volume) :=
    IntegrableOn.mono_set (hcont.continuousOn.integrableOn_compact (hBc.prod isCompact_Icc))
      (Set.prod_mono subset_closure Set.Subset.rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have hswap := integral_integral_swap (μ := volume.restrict B) (ν := volume.restrict I)
    (f := fun y t => G (AffineMap.lineMap x y t)) hi
  have hint : IntegrableOn (fun t => ∫ y in B, G (AffineMap.lineMap x y t)) I :=
    hi.integral_prod_right
  have hconst : IntegrableOn (fun _ : ℝ => (2:ℝ)^n * ∫ z in B, G z) I :=
    integrableOn_const (isCompact_Icc.measure_ne_top)
  have hb : (∫ t in I, ∫ y in B, G (AffineMap.lineMap x y t)) ≤
      ∫ _t in I, (2:ℝ)^n * ∫ z in B, G z := by
    apply setIntegral_mono_on hint hconst measurableSet_Icc
    intro t ht
    exact setIntegral_segment_second_half_le x₀
      (hG.continuousOn.integrableOn_compact hBc |>.mono_set subset_closure)
      (fun z _ => hGn z) x hx ht
  change (∫ y in B, ∫ t in I, G (AffineMap.lineMap x y t)) ≤ _
  rw [hswap]
  have hvol : (volume I).toReal = (1/2:ℝ) := by
    simp only [I, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)-1/2)]
    norm_num
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, hvol] using hb

end Wiener

namespace Wiener

/-- The fundamental theorem on a segment, before any averaging. -/
private theorem smooth_segment_integral_fderiv {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : PParabolic.Space n) :
    (∫ t : ℝ in 0..1,
      (fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) = f y - f x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (AffineMap.lineMap x y s))
      ((fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) t := by
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
  have hc : Continuous (fun t : ℝ =>
      (fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) :=
    ((hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous).clm_apply
      continuous_const
  simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)

/-- Absolute segment variation is bounded by the integral of directional variation. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.smooth_segment_abs_sub_le {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : PParabolic.Space n) :
    |f y - f x| ≤ ∫ t : ℝ in 0..1,
      |(fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)| := by
  rw [← Wiener.smooth_segment_integral_fderiv f hf x y]
  exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)

end Wiener

namespace Wiener

/-- Cauchy-Schwarz for a coordinate differential and its literal Euclidean gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.abs_clm_apply_le_euclidean_gradient {n : ℕ} (L : PParabolic.Space n →L[ℝ] ℝ)
    (v : PParabolic.Space n) :
    |L v| ≤ ‖PParabolic.HilbertVec.ofVec (fun i => L (PParabolic.FunctionSpaces.Internal.basisVec i))‖ * ‖PParabolic.HilbertVec.ofVec v‖ := by
  have hdecomp : v = ∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    simpa only [PParabolic.FunctionSpaces.Internal.basisVec] using pi_eq_sum_univ' v
  have heq : L v = PParabolic.Analysis.Internal.spatialPairing (fun i => L (PParabolic.FunctionSpaces.Internal.basisVec i)) v := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, PParabolic.Analysis.Internal.spatialPairing]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [heq, PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- Smooth segment variation with the source's Euclidean gradient length. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.smooth_segment_abs_sub_le_gradient {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : PParabolic.Space n) :
    |f y-f x| ≤ (∫ t : ℝ in 0..1,
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
  have hd : Continuous (fun t : ℝ => fderiv ℝ f (AffineMap.lineMap x y t)) :=
    (hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous
  have hc : Continuous (fun t : ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => hd.clm_apply continuous_const))
  have hdir := (hd.clm_apply (show Continuous (fun _ : ℝ => y-x) from continuous_const)).abs
  calc
    |f y-f x| ≤ ∫ t : ℝ in 0..1,
        |fderiv ℝ f (AffineMap.lineMap x y t) (y-x)| :=
      PParabolic.FunctionSpaces.Internal.smooth_segment_abs_sub_le f hf x y
    _ ≤ ∫ t : ℝ in 0..1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ :=
      intervalIntegral.integral_mono (by norm_num) (hdir.intervalIntegrable 0 1)
        ((hc.norm.mul continuous_const).intervalIntegrable 0 1)
        (fun t => PParabolic.FunctionSpaces.Internal.abs_clm_apply_le_euclidean_gradient _ _)
    _ = _ := intervalIntegral.integral_mul_const _ _

end Wiener

namespace Wiener

/-- FTC from the common midpoint to one endpoint, retaining the physical gradient norm. -/
private theorem smooth_half_segment_abs_sub_le_gradient {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : PParabolic.Space n) :
    |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤
      (∫ t in Set.Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (AffineMap.lineMap x y s))
      ((fderiv ℝ f (AffineMap.lineMap x y t)) (y-x)) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
  have hdc : Continuous (fun t : ℝ => fderiv ℝ f (AffineMap.lineMap x y t)) :=
    (hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous
  have hdir := hdc.clm_apply (show Continuous (fun _ : ℝ => y-x) from continuous_const)
  have hc : Continuous (fun t : ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => hdc.clm_apply continuous_const))
  have hFTC : (∫ t : ℝ in (1:ℝ)/2..1,
      fderiv ℝ f (AffineMap.lineMap x y t) (y-x)) =
      f y-f (AffineMap.lineMap x y ((1:ℝ)/2)) := by
    simpa only [AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hdir.intervalIntegrable ((1:ℝ)/2) 1)
  calc
    |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤
        ∫ t : ℝ in (1:ℝ)/2..1, |fderiv ℝ f (AffineMap.lineMap x y t) (y-x)| := by
      rw [← hFTC]
      exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t : ℝ in (1:ℝ)/2..1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ :=
      intervalIntegral.integral_mono (by norm_num) (hdir.abs.intervalIntegrable _ _)
        ((hc.norm.mul continuous_const).intervalIntegrable _ _)
        (fun t => PParabolic.FunctionSpaces.Internal.abs_clm_apply_le_euclidean_gradient _ _)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]

/-- Two half-segments give a symmetric pointwise estimate on the ball. -/
private theorem smooth_ball_pair_abs_sub_le {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ}
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : PParabolic.Space n)
    (hx : x ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) (hy : y ∈ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :
    |f x-f y| ≤ 2*R *
      ((∫ t in Set.Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) +
      (∫ t in Set.Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap y x t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖)) := by
  let H : PParabolic.Space n → PParabolic.Space n → ℝ := fun a b => ∫ t in Set.Icc ((1:ℝ)/2) 1,
    ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap a b t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  have hmid : AffineMap.lineMap x y ((1:ℝ)/2) = AffineMap.lineMap y x ((1:ℝ)/2) := by
    simp only [AffineMap.lineMap_apply_module]
    ext i
    change (1-(1:ℝ)/2)*x i+((1:ℝ)/2)*y i = (1-(1:ℝ)/2)*y i+((1:ℝ)/2)*x i
    ring
  have h1 := smooth_half_segment_abs_sub_le_gradient f hf x y
  have h2 := smooth_half_segment_abs_sub_le_gradient f hf y x
  rw [← hmid] at h2
  have hnorm : ‖PParabolic.HilbertVec.ofVec (y-x)‖ ≤ 2*R :=
    (norm_sub_lt_two_mul_radius x₀ x y hx hy).le
  have hnorm' : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
    change ‖PParabolic.HilbertVec.ofVec x-PParabolic.HilbertVec.ofVec y‖ = ‖PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x‖
    exact norm_sub_rev _ _
  rw [hnorm'] at h2
  have h2' : |f x-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤ H y x * (2*R) := by
    exact h2.trans (mul_le_mul_of_nonneg_left hnorm (integral_nonneg (fun t => norm_nonneg _)))
  have h1' : |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤ H x y * (2*R) := by
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm (integral_nonneg (fun t => norm_nonneg _)))
  have hp : |f x-f y| ≤ |f x-f (AffineMap.lineMap x y ((1:ℝ)/2))|+
      |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| := by
    have heq : f x-f y = (f x-f (AffineMap.lineMap x y ((1:ℝ)/2)))-
      (f y-f (AffineMap.lineMap x y ((1:ℝ)/2))) := by ring
    rw [heq]
    exact abs_sub _ _
  change |f x-f y| ≤ 2*R*(H x y+H y x)
  linarith only [hp, h1', h2']

end Wiener



namespace Wiener

/-- Fixing the first endpoint of a continuous kernel preserves continuity. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.continuous_kernel_row {n : ℕ} (H : PParabolic.Space n → PParabolic.Space n → ℝ)
    (hH : Continuous (Function.uncurry H)) (x : PParabolic.Space n) : Continuous (H x) := by
  have hc : Continuous (fun y : PParabolic.Space n => (x,y)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using! hH.comp hc

/-- Fixing the second endpoint of a continuous kernel preserves continuity. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.continuous_kernel_col {n : ℕ} (H : PParabolic.Space n → PParabolic.Space n → ℝ)
    (hH : Continuous (Function.uncurry H)) (x : PParabolic.Space n) : Continuous (fun y => H y x) := by
  have hc : Continuous (fun y : PParabolic.Space n => (y,x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using! hH.comp hc

/-- Double averaging of the two midpoint segments gives the dimension-only smooth bound. -/
private theorem smooth_ball_double_oscillation_le {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ∫ y in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x-f y|) ≤
      (2:ℝ)^(n+1)*R*((volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal *
        ∫ z in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let G : PParabolic.Space n → ℝ := fun z => ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  let H : PParabolic.Space n → PParabolic.Space n → ℝ := fun x y => ∫ t in Set.Icc ((1:ℝ)/2) 1,
    G (AffineMap.lineMap x y t)
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hG : Continuous G :=
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))).norm
  have hH : Continuous (Function.uncurry H) := PParabolic.FunctionSpaces.Internal.continuous_segment_half_average hG
  have hprod : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => H p.1 p.2)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hh := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_pair_poincareBall x₀ R hH
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hrow : IntegrableOn (fun x => ∫ y in B, H x y) B := hprod.integral_prod_left
  have hcol : IntegrableOn (fun x => ∫ y in B, H y x) B := hprod.integral_prod_right
  have hswap : (∫ x in B, ∫ y in B, H y x) = ∫ x in B, ∫ y in B, H x y :=
    (integral_integral_swap (f := H) hprod).symm
  have hpoint (x : PParabolic.Space n) (hx : x ∈ B) :
      (∫ y in B, |f x-f y|) ≤ 2*R*((∫ y in B, H x y)+(∫ y in B, H y x)) := by
    have hi1 : IntegrableOn (fun y => H x y) B :=
      PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (f := fun y => H x y) x₀ R
        (PParabolic.FunctionSpaces.Internal.continuous_kernel_row H hH x)
    have hi2 : IntegrableOn (fun y => H y x) B :=
      PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (f := fun y => H y x) x₀ R
        (PParabolic.FunctionSpaces.Internal.continuous_kernel_col H hH x)
    have hfi : IntegrableOn (fun y => |f x-f y|) B :=
      PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (f := fun y => |f x-f y|) x₀ R
        (by fun_prop)
    have hh := setIntegral_mono_on hfi ((hi1.add hi2).const_mul (2*R)) hBm
      (fun y hy => smooth_ball_pair_abs_sub_le x₀ f hf x y hx hy)
    change (∫ y in B, |f x-f y|) ≤ ∫ y in B, 2*R*(H x y+H y x) at hh
    rwa [integral_const_mul, integral_add (f := fun y => H x y) (g := fun y => H y x) hi1 hi2] at hh
  have hfp : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hc : Continuous (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|) := by fun_prop
    have hh := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_pair_poincareBall x₀ R hc
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hi := setIntegral_mono_on hfp.integral_prod_left
    ((hrow.add hcol).const_mul (2*R)) hBm hpoint
  change (∫ x in B, ∫ y in B, |f x-f y|) ≤
    ∫ x in B, 2*R*((∫ y in B, H x y)+(∫ y in B, H y x)) at hi
  rw [integral_const_mul, integral_add (f := fun x => ∫ y in B, H x y)
    (g := fun x => ∫ y in B, H y x) hrow hcol, hswap] at hi
  let K : ℝ := (1/2:ℝ)*((2:ℝ)^n * ∫ z in B, G z)
  have hK : IntegrableOn (fun _ : PParabolic.Space n => K) B :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  have hb := setIntegral_mono_on hrow hK hBm
    (fun x hx => integral_segment_half_average_le x₀ R hG (fun z => norm_nonneg _) x hx)
  have hb' : (∫ x in B, ∫ y in B, H x y) ≤ (volume B).toReal*K := by
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using hb
  have hm := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 4*R from by linarith only [hR])
  change (∫ x in B, ∫ y in B, |f x-f y|) ≤ (2:ℝ)^(n+1)*R*((volume B).toReal*∫ z in B, G z)
  dsimp only [K] at hm
  rw [pow_succ] 
  linarith only [hi, hm]

end Wiener

namespace Wiener

/-- Subtracting two literal ball averages commutes with averaging. -/
private theorem ballAverage_sub {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    {f g : PParabolic.Space n → ℝ} (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    (hg : IntegrableOn g (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :
    PParabolic.FunctionSpaces.Internal.ballAverage x₀ R (fun x => f x - g x) =
      PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R g := by
  simp only [PParabolic.FunctionSpaces.Internal.ballAverage, integral_sub hf hg, mul_sub]

/-- The average of a difference is controlled by its absolute integral. -/
private theorem abs_ballAverage_sub_le {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    {f g : PParabolic.Space n → ℝ} (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    (hg : IntegrableOn g (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :
    |PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R g| ≤
      (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - g x| := by
  rw [← ballAverage_sub x₀ R hf hg, PParabolic.FunctionSpaces.Internal.ballAverage, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Pointwise averaging inequality, without a boundary condition on f. -/
private theorem abs_sub_ballAverage_le_average_abs_sub {n : ℕ} (x₀ : PParabolic.Space n)
    {R : ℝ} (hR : 0 < R) {f : PParabolic.Space n → ℝ}
    (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) (x : PParabolic.Space n) :
    |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f| ≤
      (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal⁻¹ *
        ∫ y in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - f y| := by
  have hm : (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (PParabolic.FunctionSpaces.Internal.volume_poincareBall_pos x₀ hR).ne'
      (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne).ne'
  have hc : IntegrableOn (fun _ : PParabolic.Space n => f x) (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  have heq : f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f =
      (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal⁻¹ *
        ∫ y in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, (f x - f y) := by
    rw [integral_sub hc hf, integral_const]
    simp only [PParabolic.FunctionSpaces.Internal.ballAverage, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

end Wiener

namespace Wiener

/-- The full smooth mean Poincare estimate, with one explicit dimensional constant. -/
private theorem smooth_ball_mean_poincare_l1 {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) ≤
      (2:ℝ)^(n+1)*R * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let m := (volume B).toReal
  let J := ∫ x in B, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  have hm : m ≠ 0 :=
    (ENNReal.toReal_pos (PParabolic.FunctionSpaces.Internal.volume_poincareBall_pos x₀ hR).ne'
      (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne).ne'
  have hBm : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measurableSet
  have hfi := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R hf.continuous
  have hO : IntegrableOn (fun x => |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) B :=
    PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R (by fun_prop)
  have hprod : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hc : Continuous (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|) := by fun_prop
    have hh := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_pair_poincareBall x₀ R hc
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hL : IntegrableOn (fun x => ∫ y in B, |f x-f y|) B := hprod.integral_prod_left
  have hi := setIntegral_mono_on hO (hL.const_mul m⁻¹) hBm
    (fun x _ => abs_sub_ballAverage_le_average_abs_sub x₀ hR hfi x)
  change (∫ x in B, |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) ≤
    ∫ x in B, m⁻¹*(∫ y in B, |f x-f y|) at hi
  rw [integral_const_mul] at hi
  have hb := mul_le_mul_of_nonneg_left (smooth_ball_double_oscillation_le x₀ hR f hf)
    (inv_nonneg.mpr (ENNReal.toReal_nonneg : 0 ≤ m))
  have heq : m⁻¹*((2:ℝ)^(n+1)*R*(m*J)) = (2:ℝ)^(n+1)*R*J := by
    calc
      m⁻¹*((2:ℝ)^(n+1)*R*(m*J)) = (m⁻¹*m)*((2:ℝ)^(n+1)*R*J) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hm, one_mul]
  change (∫ x in B, |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) ≤ (2:ℝ)^(n+1)*R*J
  exact hi.trans (heq ▸ hb)

end Wiener

namespace Wiener

/-- Euclidean length is bounded by the sum of the coordinate lengths. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs {n : ℕ} (v : PParabolic.Space n) :
    ‖PParabolic.HilbertVec.ofVec v‖ ≤ ∑ i : Fin n, |v i| := by
  have hd : v = ∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    simpa only [PParabolic.FunctionSpaces.Internal.basisVec] using pi_eq_sum_univ' v
  have heq : PParabolic.HilbertVec.ofVec v = ∑ i : Fin n, v i • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    change (PParabolic.HilbertVec.ofVecL n) v = _
    conv_lhs => rw [hd]
    simp only [map_sum, map_smul, PParabolic.HilbertVec.ofVecL_apply]
  have hn (i : Fin n) : ‖PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin n => ℝ) 2 i (1:ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  rw [heq]
  calc
    ‖∑ i : Fin n, v i • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)‖ ≤
        ∑ i : Fin n, ‖v i • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul, hn, Real.norm_eq_abs, mul_one]

/-- Coordinate L1 error controls the integral of the actual Euclidean vector error. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integral_norm_ofVec_le_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {g : α → PParabolic.Space n} (hg : ∀ i : Fin n, Integrable (fun x => g x i) μ) :
    (∫ x, ‖PParabolic.HilbertVec.ofVec (g x)‖ ∂μ) ≤ ∑ i : Fin n, ∫ x, |g x i| ∂μ := by
  have hv : Integrable g μ := integrable_pi_iff.mpr hg
  have he : Integrable (fun x => ‖PParabolic.HilbertVec.ofVec (g x)‖) μ :=
    ((PParabolic.HilbertVec.ofVecL n).integrable_comp hv).norm
  have hs : Integrable (fun x => ∑ i : Fin n, |g x i|) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hg i).abs)
  have hi := integral_mono he hs (fun x => PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs (g x))
  rwa [integral_finsetSum Finset.univ (fun i _ => (hg i).abs)] at hi

end Wiener

namespace Wiener

/-- One-sided stability of mean oscillation under L1 perturbation. -/
private theorem ball_mean_oscillation_le_add_l1 {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) {f g : PParabolic.Space n → ℝ}
    (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    (hg : IntegrableOn g (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :
    (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) ≤
      (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |g x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R g|) +
        2 * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - g x| := by
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let m := PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f
  let k := PParabolic.FunctionSpaces.Internal.ballAverage x₀ R g
  have hmB : (volume B).toReal ≠ 0 :=
    (ENNReal.toReal_pos (PParabolic.FunctionSpaces.Internal.volume_poincareBall_pos x₀ hR).ne'
      (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne).ne'
  have hconst (c : ℝ) : IntegrableOn (fun _ : PParabolic.Space n => c) B :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  have hfm : IntegrableOn (fun x => |f x - m|) B := (hf.sub (hconst m)).abs
  have hgk : IntegrableOn (fun x => |g x - k|) B := (hg.sub (hconst k)).abs
  have hfg : IntegrableOn (fun x => |f x - g x|) B := (hf.sub hg).abs
  have hpoint (x : PParabolic.Space n) :
      |f x - m| ≤ |g x - k| + |f x - g x| + |m - k| := by
    have heq : f x - m = (g x - k) + (f x - g x) - (m - k) := by ring
    rw [heq]
    linarith only [abs_sub ((g x-k)+(f x-g x)) (m-k),
      abs_add_le (g x-k) (f x-g x)]
  have hi := integral_mono hfm ((hgk.add hfg).add (hconst |m-k|)) hpoint
  change (∫ x in B, |f x-m|) ≤
    ∫ x in B, (|g x-k| + |f x-g x|) + |m-k| at hi
  rw [integral_add (f := fun x => |g x-k|+|f x-g x|)
      (g := fun _ => |m-k|) (hgk.add hfg) (hconst |m-k|),
    integral_add (f := fun x => |g x-k|) (g := fun x => |f x-g x|) hgk hfg,
    integral_const] at hi
  simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hi
  have hav : (volume B).toReal * |m-k| ≤ ∫ x in B, |f x - g x| := by
    have hh := mul_le_mul_of_nonneg_left (abs_ballAverage_sub_le x₀ R hf hg)
      (ENNReal.toReal_nonneg : 0 ≤ (volume B).toReal)
    change (volume B).toReal * |m-k| ≤
      (volume B).toReal * ((volume B).toReal⁻¹ * ∫ x in B, |f x - g x|) at hh
    simpa only [← mul_assoc, mul_inv_cancel₀ hmB, one_mul] using hh
  change (∫ x in B, |f x-m|) ≤ (∫ x in B, |g x-k|) +
    2 * ∫ x in B, |f x-g x|
  linarith only [hi, hav]

/-- Mean oscillation is a Lipschitz functional of the value in L1. -/
private theorem abs_ball_mean_oscillation_sub_le {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) {f g : PParabolic.Space n → ℝ}
    (hf : IntegrableOn f (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R))
    (hg : IntegrableOn g (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :
    |(∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) -
      (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |g x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R g|)| ≤
        2 * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - g x| := by
  apply abs_le.mpr
  have hfg := ball_mean_oscillation_le_add_l1 x₀ hR hf hg
  have hgf := ball_mean_oscillation_le_add_l1 x₀ hR hg hf
  simp_rw [abs_sub_comm (g _) (f _)] at hgf
  constructor <;> linarith only [hfg, hgf]

end Wiener

namespace Wiener
theorem _root_.PParabolic.FunctionSpaces.Internal.abs_integral_norm_sub_le_l1 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, ‖f x‖ ∂μ) - ∫ x, ‖g x‖ ∂μ| ≤ ∫ x, ‖f x-g x‖ ∂μ := by
  rw [← integral_sub hf.norm hg.norm]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hf.norm.sub hg.norm).abs (hf.sub hg).norm
      (fun x => abs_norm_sub_norm_le (f x) (g x)))

end Wiener

namespace Wiener
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_ball_mean_poincare_l1 (n : ℕ) (_hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
      ∀ f : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R),
        (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f.toFun|) ≤
          C * R * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖PParabolic.HilbertVec.ofVec (f.grad x)‖ := by
  let C : ℝ := (2:ℝ)^(n+1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR u
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let U : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  have hui : IntegrableOn u.toFun B := memLp_one_iff_integrable.mp u.memLp
  have hug (i : Fin n) : IntegrableOn (fun x => u.grad x i) B :=
    memLp_one_iff_integrable.mp (u.gradMemLp i)
  have huvec : Integrable u.grad (volume.restrict B) := integrable_pi_iff.mpr hug
  have hUi : Integrable U (volume.restrict B) := (PParabolic.HilbertVec.ofVecL n).integrable_comp huvec
  apply le_of_forall_pos_le_add
  intro δ hδ
  let K := C*R+2
  have hCR : 0 ≤ C*R := mul_nonneg hC.le hR.le
  have hK : 0 < K := by dsimp only [K]; linarith only [hCR]
  obtain ⟨f, hfs, happ⟩ := Wiener.exists_smooth_w11_ball_approximation_error_lt x₀ hR u
    (div_pos hδ hK)
  let Df : PParabolic.Space n → PParabolic.Space n := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let F : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (Df x)
  let E := ∫ x in B, ‖f x-u x‖
  let S := ∑ i : Fin n, ∫ x in B, ‖Df x i-u.grad x i‖
  have hfi : IntegrableOn f B := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R hfs.continuous
  have hdf (i : Fin n) : IntegrableOn (fun x => Df x i) B :=
    PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall x₀ R
      ((hfs.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hFvec : Integrable Df (volume.restrict B) := integrable_pi_iff.mpr hdf
  have hFi : Integrable F (volume.restrict B) := (PParabolic.HilbertVec.ofVecL n).integrable_comp hFvec
  have hdiff := PParabolic.FunctionSpaces.Internal.integral_norm_ofVec_le_sum (g := fun x i => Df x i-u.grad x i)
    (fun i => (hdf i).sub (hug i))
  have hnorm := PParabolic.FunctionSpaces.Internal.abs_integral_norm_sub_le_l1 hFi hUi
  have hgrad : (∫ x in B, ‖F x‖) ≤ (∫ x in B, ‖U x‖)+S := by
    have hupper := le_abs_self ((∫ x in B, ‖F x‖)-(∫ x in B, ‖U x‖))
    change (∫ x in B, ‖F x-U x‖) ≤ S at hdiff
    linarith only [hupper, hnorm, hdiff]
  have hmean := Wiener.ball_mean_oscillation_le_add_l1 x₀ hR hui hfi
  have hsmooth := Wiener.smooth_ball_mean_poincare_l1 x₀ hR f hfs
  have hE : 0 ≤ E := integral_nonneg (fun x => norm_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => norm_nonneg _))
  have hsmall : E+S < δ/K := happ
  have herr : K*(E+S) < δ := by
    have hh := mul_lt_mul_of_pos_left hsmall hK
    have heq : K*(δ/K) = δ := by field_simp
    rwa [heq] at hh
  have hgrad' := mul_le_mul_of_nonneg_left hgrad hCR
  have hweighted : C*R*S+2*E ≤ K*(E+S) := by
    have hh1 : 0 ≤ (C*R)*E := mul_nonneg hCR hE
    have hh2 : 0 ≤ 2*S := mul_nonneg (by norm_num) hS
    dsimp only [K]
    linarith only [hh1, hh2]
  have hmean' : (∫ x in B, |u x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R u.toFun|) ≤
      (∫ x in B, |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|)+2*E := by
    simpa only [B, E, Real.norm_eq_abs, abs_sub_comm] using! hmean
  change (∫ x in B, |f x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f|) ≤ C*R*(∫ x in B, ‖F x‖) at hsmooth
  change (∫ x in B, |u x-PParabolic.FunctionSpaces.Internal.ballAverage x₀ R u.toFun|) ≤ C*R*(∫ x in B, ‖U x‖)+δ
  linarith only [hmean', hsmooth, hgrad', hweighted, herr]
end Wiener
