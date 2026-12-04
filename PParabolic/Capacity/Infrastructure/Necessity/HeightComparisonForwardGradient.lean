/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.Basic.Integrability
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Wiener
namespace Wiener.Necessity

/-- The height-difference field of the actual compact potentials is bounded
pointwise on their common continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    ∀ z ∈ PParabolic.Capacity.continuation d, |q z| ≤ lambda := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  intro z hz
  have hz1 : z ∈ PParabolic.Capacity.continuation dOne := by
    simpa only [PParabolic.Capacity.continuation, dOne] using hz
  have hzL : z ∈ PParabolic.Capacity.continuation dLambda := by
    simpa only [PParabolic.Capacity.continuation, dLambda] using hz
  have hOne := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne).2.2.1 ⟨z, hz1⟩
  have hLambda := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda).2.2.1 ⟨z, hzL⟩
  change 0 ≤ POne z ∧ POne z ≤ 1 at hOne
  change 0 ≤ PLambda z ∧ PLambda z ≤ lambda at hLambda
  have hprod0 : 0 ≤ lambda * POne z := mul_nonneg hlambda.1.le hOne.1
  have hprod1 : lambda * POne z ≤ lambda := by
    nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr hOne.2)]
  change |lambda * POne z - PLambda z| ≤ lambda
  apply abs_le.mpr
  constructor <;> nlinarith [hprod0, hprod1, hLambda.1, hLambda.2]

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s / τ)) (Ioi b) := by
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => τ⁻¹ * s) atTop atTop :=
      (tendsto_id.const_mul_atTop (inv_pos.mpr hτ))
    have heq : (fun s : ℝ => Real.exp (-s / τ)) =
        (fun s => Real.exp (-(τ⁻¹ * s))) := by
      funext s
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have ht' : Tendsto (fun s : ℝ => -τ * Real.exp (-s / τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (-τ)
  apply integrableOn_Ioi_deriv_of_nonneg (g := fun s => -τ * Real.exp (-s / τ))
    (l := 0) ?_ ?_ (fun s _ => (Real.exp_pos _).le) ht'
  · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).continuousWithinAt)
  · intro s _
    have hd := ((Real.hasDerivAt_exp (-s/τ)).comp s
      ((hasDerivAt_id s).neg.div_const τ)).const_mul (-τ)
    have htau : τ ≠ 0 := ne_of_gt hτ
    have hd' : HasDerivAt (fun s : ℝ => -τ * Real.exp (-s / τ))
        (-τ * (Real.exp (-s / τ) * (-1 / τ))) s := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq] using hd
    convert hd' using 1
    field_simp

/-- Bounded measurable time sections satisfy the weighted-tail hypothesis. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded {f : ℝ → ℝ} {τ b M : ℝ}
    (hτ : 0 < τ) (hf : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hbound : ∀ s ∈ Ioi b, |f s| ≤ M) :
    IntegrableOn (fun s => f s * Real.exp (-s / τ)) (Ioi b) := by
  have hi := (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ b).const_mul M
  apply hi.mono' (hf.mul ((Real.continuous_exp.comp (continuous_id.neg.div_const τ)).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change |f s * Real.exp (-s / τ)| ≤ M * Real.exp (-s / τ)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hbound s hs) (Real.exp_pos _).le


/-- The forward exponential kernel has mass one. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    τ⁻¹ * (∫ s in Ioi t, Real.exp ((t-s)/τ)) = 1 := by
  have he (s : ℝ) : Real.exp ((t-s)/τ) =
      Real.exp (t/τ) * Real.exp (-s/τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : IntegrableOn (fun s : ℝ => Real.exp ((t-s)/τ)) (Ioi t) := by
    have heq : (fun s : ℝ => Real.exp ((t-s)/τ)) =
        (fun s => Real.exp (t/τ) * Real.exp (-s/τ)) := funext he
    rw [heq]
    exact (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ t).const_mul (Real.exp (t/τ))
  have ht : Tendsto (fun s : ℝ => Real.exp (-s/τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => τ⁻¹*s) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr hτ)
    have heq : (fun s : ℝ => Real.exp (-s/τ)) =
        (fun s => Real.exp (-(τ⁻¹*s))) := by
      funext s
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hlim : Tendsto (fun s : ℝ => -τ * Real.exp ((t-s)/τ)) atTop (𝓝 0) := by
    have h := (ht.const_mul (Real.exp (t/τ))).const_mul (-τ)
    simpa only [mul_zero, he] using h
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -τ * Real.exp ((t-s)/τ))
      (Real.exp ((t-s)/τ)) s := by
    have hh := ((Real.hasDerivAt_exp ((t-s)/τ)).comp s
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).div_const τ)).const_mul (-τ)
    have hh' : HasDerivAt (fun s : ℝ => -τ * Real.exp ((t-s)/τ))
        (-τ * (Real.exp ((t-s)/τ) * (-1/τ))) s := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub] using hh
    have hτne : τ ≠ 0 := ne_of_gt hτ
    convert hh' using 1
    field_simp
  have hc : Continuous (fun s : ℝ => -τ * Real.exp ((t-s)/τ)) := by fun_prop
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun s _ => hd s) hi hlim
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hI' : (∫ s in Ioi t, Real.exp ((t-s)/τ)) = τ := by
    simpa using hI
  rw [hI', inv_mul_cancel₀ hτne]

/-- A bounded measurable time section has a forward exponential average
with the same bound at every later time. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le {f : ℝ → ℝ} {τ b M : ℝ}
    (hτ : 0 < τ) (hf : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hbound : ∀ s ∈ Ioi b, |f s| ≤ M) {t : ℝ} (ht : b < t) :
    |τ⁻¹ * (∫ s in Ioi t, f s * Real.exp ((t-s)/τ))| ≤ M := by
  have hkernel : IntegrableOn (fun s : ℝ => Real.exp ((t-s)/τ)) (Ioi t) := by
    have hi := (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ t).const_mul (Real.exp (t/τ))
    have heq : (fun s : ℝ => Real.exp ((t-s)/τ)) =
        (fun s => Real.exp (t/τ) * Real.exp (-s/τ)) := by
      funext s
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact hi
  have hw := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hf hbound
  have hi : IntegrableOn (fun s => f s * Real.exp ((t-s)/τ)) (Ioi t) := by
    have hw' := (hw.mono_set (by intro s hs; exact ht.trans hs)).const_mul (Real.exp (t/τ))
    have heq : (fun s => f s * Real.exp ((t-s)/τ)) =
        (fun s => Real.exp (t/τ) * (f s * Real.exp (-s/τ))) := by
      funext s
      rw [show (t-s)/τ = t/τ + (-s/τ) by ring, Real.exp_add]
      ring
    rw [heq]
    exact hw' 
  have hmono : (∫ s in Ioi t, ‖f s * Real.exp ((t-s)/τ)‖) ≤
      ∫ s in Ioi t, M * Real.exp ((t-s)/τ) := by
    apply integral_mono_ae hi.norm (hkernel.const_mul M)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hbound s (ht.trans hs)) (Real.exp_pos _).le
  calc
    |τ⁻¹ * (∫ s in Ioi t, f s * Real.exp ((t-s)/τ))| =
        τ⁻¹ * ‖∫ s in Ioi t, f s * Real.exp ((t-s)/τ)‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hτ), Real.norm_eq_abs]
    _ ≤ τ⁻¹ * (∫ s in Ioi t, ‖f s * Real.exp ((t-s)/τ)‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_pos.mpr hτ).le
    _ ≤ τ⁻¹ * (∫ s in Ioi t, M * Real.exp ((t-s)/τ)) :=
      mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hτ).le
    _ = M := by
      rw [integral_const_mul]
      calc
        τ⁻¹ * (M * ∫ s in Ioi t, Real.exp ((t-s)/τ)) =
            M * (τ⁻¹ * ∫ s in Ioi t, Real.exp ((t-s)/τ)) := by ring
        _ = M := by rw [PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ t, mul_one]

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Both literal forward averages of the actual height-difference tests
are bounded by lambda on almost every spatial section. -/
private theorem compactPotential_height_forward_averages_abs_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius), ∀ t ∈ Ioi d.bottom,
      |τ⁻¹ * (∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ))| ≤ lambda ∧
      |τ⁻¹ * (∫ s in Ioi t, (-lambda * q (x,s)) * Real.exp ((t-s)/τ))| ≤ lambda := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  have hsource1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have hsourceL := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsource1.2.1.1.1
  have hmL : AEStronglyMeasurable PLambda ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsourceL.2.1.1.1
  have hqbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
  dsimp only at hqbound
  filter_upwards [hm1.prodMk_left, hmL.prodMk_left,
    ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx1 hxL hxball
  have hqmeas : AEStronglyMeasurable (fun s => q (x,s))
      (volume.restrict (Ioi d.bottom)) := (hx1.const_mul lambda).sub hxL
  have hq (s : ℝ) (hs : s ∈ Ioi d.bottom) : |q (x,s)| ≤ lambda := by
    exact hqbound (x,s) ⟨hxball,hs⟩
  have hqscaled (s : ℝ) (hs : s ∈ Ioi d.bottom) : |-lambda * q (x,s)| ≤ lambda := by
    rw [abs_mul, abs_neg, abs_of_pos hlambda.1]
    have hmul := mul_le_mul_of_nonneg_left (hq s hs) hlambda.1.le
    nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr hlambda.2)]
  intro t ht
  exact ⟨PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ hqmeas hq ht,
    PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ (hqmeas.const_mul (-lambda)) hqscaled ht⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A literal forward exponential average of a jointly measurable field is
jointly measurable on every later finite slab. -/
private theorem forward_exponential_average_aestronglyMeasurable
    {n : ℕ} (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b a c τ : ℝ) (hba : b < a) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : AEStronglyMeasurable q (volume.restrict (B ×ˢ Ioi b))) :
    AEStronglyMeasurable
      (fun z => τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ))
      (volume.restrict (B ×ˢ Ioo a c)) := by
  let qrep : PParabolic.Space n × ℝ → ℝ := hq.mk q
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (B ×ˢ Ioo a c)
  let F : (PParabolic.Space n × ℝ) × ℝ → ℝ := fun w =>
    if w.1.2 < w.2 then qrep (w.1.1,w.2) * Real.exp ((w.1.2-w.2)/τ) else 0
  have hmap : Measurable (fun w : (PParabolic.Space n × ℝ) × ℝ => (w.1.1,w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hqrep : Measurable qrep := hq.stronglyMeasurable_mk.measurable
  have htime : Measurable (fun w : (PParabolic.Space n × ℝ) × ℝ => w.1.2) :=
    measurable_snd.comp measurable_fst
  have hF : Measurable F := by
    dsimp only [F]
    apply Measurable.ite (measurableSet_lt htime measurable_snd)
    · exact (hqrep.comp hmap).mul
        (Real.continuous_exp.measurable.comp ((htime.sub measurable_snd).div_const τ))
    · exact measurable_const
  have hIntegral : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, F (z,s)) μ :=
    hF.aestronglyMeasurable.integral_prod_right'
  have hRep : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => τ⁻¹ * ∫ s in Ioi z.2,
        qrep (z.1,s) * Real.exp ((z.2-s)/τ)) μ := by
    have heq (z : PParabolic.Space n × ℝ) : (∫ s : ℝ, F (z,s)) =
        ∫ s in Ioi z.2, qrep (z.1,s) * Real.exp ((z.2-s)/τ) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with s
      simp [F, Set.indicator, mem_Ioi]
    simpa only [heq] using hIntegral.const_mul τ⁻¹
  have hsec : ∀ᵐ x ∂volume.restrict B, ∀ᵐ s ∂volume.restrict (Ioi b),
      q (x,s) = qrep (x,s) := by
    have hae : ∀ᵐ z ∂((volume.restrict B).prod (volume.restrict (Ioi b))),
        q z = qrep z := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hq.ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hae
  have hsecQ : ∀ᵐ z ∂μ, ∀ᵐ s ∂volume.restrict (Ioi b),
      q (z.1,s) = qrep (z.1,s) := by
    have h := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict B) (ν := volume.restrict (Ioo a c))).ae hsec
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    exact h
  apply hRep.congr
  filter_upwards [hsecQ, ae_restrict_mem (hB.prod measurableSet_Ioo)] with z hz hzm
  have hsub : Ioi z.2 ⊆ Ioi b := by
    intro s hs
    exact (hba.trans hzm.2.1).trans hs
  have heq : (∫ s in Ioi z.2, qrep (z.1,s) * Real.exp ((z.2-s)/τ)) =
      ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ) := by
    apply integral_congr_ae
    filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with s hs
    rw [hs]
  rw [heq]

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual two forward averages and their exact time-derivative fields
belong to the required finite-slab Lp and L2 spaces. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    MemLp q 2 (volume.restrict Q) ∧
    MemLp avg p.q (volume.restrict Q) ∧ MemLp avg 2 (volume.restrict Q) ∧
    MemLp (fun z => (avg z - q z)/τ) 2 (volume.restrict Q) ∧
    MemLp avgOne p.q (volume.restrict Q) ∧ MemLp avgOne 2 (volume.restrict Q) ∧
    MemLp (fun z => (avgOne z - (-lambda * q z))/τ) 2 (volume.restrict Q) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
  have hQbounded : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hsource1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have hsourceL := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne (volume.restrict (B ×ˢ Ioi d.bottom)) := by
    exact hsource1.2.1.1.1
  have hmL : AEStronglyMeasurable PLambda (volume.restrict (B ×ˢ Ioi d.bottom)) := by
    exact hsourceL.2.1.1.1
  have hq : AEStronglyMeasurable q (volume.restrict (B ×ˢ Ioi d.bottom)) :=
    (hm1.const_mul lambda).sub hmL
  have hQsub : Q ⊆ B ×ˢ Ioi d.bottom := by
    intro z hz
    exact ⟨hz.1,hba.trans hz.2.1⟩
  have hqQ := hq.mono_measure (Measure.restrict_mono_set volume hQsub)
  have havg := Wiener.Necessity.forward_exponential_average_aestronglyMeasurable B hB
    d.bottom a c τ hba q hq
  have havgOne := Wiener.Necessity.forward_exponential_average_aestronglyMeasurable B hB
    d.bottom a c τ hba (fun z => -lambda * q z) (hq.const_mul (-lambda))
  have hbx := Wiener.Necessity.compactPotential_height_forward_averages_abs_le hn p hp d lambda hlambda hτ
  dsimp only at hbx
  have hbQ : ∀ᵐ z ∂volume.restrict Q, |avg z| ≤ lambda ∧ |avgOne z| ≤ lambda := by
    have hh := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict B) (ν := volume.restrict (Ioo a c))).ae hbx
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hh
    filter_upwards [hh,ae_restrict_mem (hB.prod measurableSet_Ioo)] with z hz hzQ
    exact hz z.2 (hba.trans hzQ.2.1)
  have hqbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
  dsimp only at hqbound
  have hq2 : MemLp q 2 (volume.restrict Q) := by
    apply MemLp.of_bound hqQ lambda
    filter_upwards [ae_restrict_mem (hB.prod measurableSet_Ioo)] with z hz
    simpa only [Real.norm_eq_abs] using hqbound z (hQsub hz)
  have hA : MemLp avg p.q (volume.restrict Q) := by
    apply MemLp.of_bound havg lambda
    filter_upwards [hbQ] with z hz
    simpa only [Real.norm_eq_abs] using hz.1
  have hA2 : MemLp avg 2 (volume.restrict Q) := by
    apply MemLp.of_bound havg lambda
    filter_upwards [hbQ] with z hz
    simpa only [Real.norm_eq_abs] using hz.1
  have hO : MemLp avgOne p.q (volume.restrict Q) := by
    apply MemLp.of_bound havgOne lambda
    filter_upwards [hbQ] with z hz
    simpa only [Real.norm_eq_abs] using hz.2
  have hO2 : MemLp avgOne 2 (volume.restrict Q) := by
    apply MemLp.of_bound havgOne lambda
    filter_upwards [hbQ] with z hz
    simpa only [Real.norm_eq_abs] using hz.2
  have hD : MemLp (fun z => (avg z - q z)/τ) 2 (volume.restrict Q) := by
    convert (hA2.sub hq2).const_mul τ⁻¹ using 1
    funext z
    simp [div_eq_mul_inv, mul_comm]
  have hD1 : MemLp (fun z => (avgOne z - (-lambda * q z))/τ) 2
      (volume.restrict Q) := by
    convert (hO2.sub (hq2.const_mul (-lambda))).const_mul τ⁻¹ using 1
    funext z
    simp [div_eq_mul_inv, mul_comm]
  exact ⟨hq2,hA,hA2,hD,hO,hO2,hD1⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A smooth compact time cutoff preserves finite-slab Lp values and the
L2 product-rule derivative field. -/
private theorem forward_average_cutoff_memLp {n : ℕ} (p : PParabolic.Exponent)
    (μ : Measure (PParabolic.Space n × ℝ)) (u d : PParabolic.Space n × ℝ → ℝ)
    (hu : MemLp u p.q μ) (hu2 : MemLp u 2 μ) (hd : MemLp d 2 μ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    MemLp (fun z => θ z.2 * u z) p.q μ ∧
    MemLp (fun z => θ z.2 * u z) 2 μ ∧
    MemLp (fun z => deriv θ z.2 * u z + θ z.2 * d z) 2 μ := by
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  have hθtop : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ μ :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC (mem_range_self z.2))
  have hθd : Continuous (deriv θ) := hθ.continuous_deriv (by norm_num)
  obtain ⟨D,hD⟩ := hθd.norm.bddAbove_range_of_hasCompactSupport hcθ.deriv.norm
  have hθdtop : MemLp (fun z : PParabolic.Space n × ℝ => deriv θ z.2) ∞ μ :=
    memLp_top_of_bound (hθd.comp continuous_snd).aestronglyMeasurable D
      (Eventually.of_forall fun z => hD (mem_range_self z.2))
  have hp : MemLp (fun z => θ z.2 * u z) p.q μ := by
    change MemLp ((fun z : PParabolic.Space n × ℝ => θ z.2) * u) p.q μ
    exact hu.mul (p := ∞) (q := p.q) (r := p.q) hθtop
  have h2 : MemLp (fun z => θ z.2 * u z) 2 μ := by
    change MemLp ((fun z : PParabolic.Space n × ℝ => θ z.2) * u) 2 μ
    exact hu2.mul (p := ∞) (q := 2) (r := 2) hθtop
  have hd1 : MemLp (fun z => deriv θ z.2 * u z) 2 μ := by
    change MemLp ((fun z : PParabolic.Space n × ℝ => deriv θ z.2) * u) 2 μ
    exact hu2.mul (p := ∞) (q := 2) (r := 2) hθdtop
  have hd2 : MemLp (fun z => θ z.2 * d z) 2 μ := by
    change MemLp ((fun z : PParabolic.Space n × ℝ => θ z.2) * d) 2 μ
    exact hd.mul (p := ∞) (q := 2) (r := 2) hθtop
  exact ⟨hp,h2,hd1.add hd2⟩

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Both actual time-truncated forward tests and their product-rule derivative
fields have finite-slab Lp and L2 regularity. -/
private theorem compactPotential_height_forward_cutoff_memLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    (MemLp (fun z => θ z.2 * avg z) p.q (volume.restrict Q) ∧
      MemLp (fun z => θ z.2 * avg z) 2 (volume.restrict Q) ∧
      MemLp (fun z => deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ))
        2 (volume.restrict Q)) ∧
    (MemLp (fun z => θ z.2 * avgOne z) p.q (volume.restrict Q) ∧
      MemLp (fun z => θ z.2 * avgOne z) 2 (volume.restrict Q) ∧
      MemLp (fun z => deriv θ z.2 * avgOne z +
        θ z.2 * ((avgOne z-(-lambda*q z))/τ)) 2 (volume.restrict Q)) := by
  have h := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ a c hba
  dsimp only at h ⊢
  exact ⟨forward_average_cutoff_memLp p _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 θ hθ hcθ,
    forward_average_cutoff_memLp p _ _ _ h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2 θ hθ hcθ⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_const_mul (f : ℝ → ℝ) (c τ t : ℝ) :
    τ⁻¹ * (∫ s in Ioi t, (c * f s) * Real.exp ((t-s)/τ)) =
      c * (τ⁻¹ * (∫ s in Ioi t, f s * Real.exp ((t-s)/τ))) := by
  simp_rw [mul_assoc, integral_const_mul]
  ring


theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt {f : ℝ → ℝ} {τ b : ℝ}
    (hτ : 0 < τ)
    (hf : IntegrableOn (fun s => f s * Real.exp (-s / τ)) (Ioi b)) :
    ∀ᵐ t ∂volume.restrict (Ioi b),
      HasDerivAt (fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ))
        ((τ⁻¹ * (∫ s in Ioi t, f s * Real.exp ((t-s)/τ)) - f t) / τ) t := by
  let w : ℝ → ℝ := fun s => f s * Real.exp (-s / τ)
  let wi : ℝ → ℝ := (Ioi b).indicator w
  have hwi : Integrable wi volume := hf.integrable_indicator measurableSet_Ioi
  have hprim := LocallyIntegrable.ae_hasDerivAt_integral hwi.locallyIntegrable
  have htail (u : ℝ) (hu : b < u) :
      (∫ s in Ioi u, w s) = (∫ s in Ioi b, w s) - ∫ s in b..u, wi s := by
    have hdis : Disjoint (Ioc b u) (Ioi u) := by
      simp only [Set.disjoint_left, mem_Ioc, mem_Ioi]
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy
    have hsplit := setIntegral_union hdis measurableSet_Ioi
      (hf.mono_set (by intro x hx; exact hx.1))
      (hf.mono_set (by intro x hx; exact lt_trans hu hx))
    rw [Ioc_union_Ioi_eq_Ioi hu.le] at hsplit
    have hi : (∫ s in b..u, wi s) = ∫ s in Ioc b u, w s := by
      rw [intervalIntegral.integral_of_le hu.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp [wi, hs.1]
    rw [hi]
    linarith
  have hfactor (u : ℝ) :
      τ⁻¹ * (∫ s in Ioi u, f s * Real.exp ((u-s)/τ)) =
        τ⁻¹ * Real.exp (u/τ) * (∫ s in Ioi u, w s) := by
    have heq (s : ℝ) : f s * Real.exp ((u-s)/τ) =
        Real.exp (u/τ) * w s := by
      dsimp only [w]
      rw [show (u-s)/τ = u/τ + (-s/τ) by ring, Real.exp_add]
      ring
    simp_rw [heq, integral_const_mul]
    ring
  filter_upwards [ae_restrict_of_ae hprim, ae_restrict_mem measurableSet_Ioi] with t ht htb
  have hlocal : (fun u => ∫ s in Ioi u, w s) =ᶠ[𝓝 t]
      (fun u => (∫ s in Ioi b, w s) - ∫ s in b..u, wi s) := by
    filter_upwards [Ioi_mem_nhds htb] with u hu
    exact htail u hu
  have hdertail : HasDerivAt (fun u => ∫ s in Ioi u, w s) (-w t) t := by
    have hp := (hasDerivAt_const t (∫ s in Ioi b, w s)).fun_sub (ht b)
    have hp' : HasDerivAt (fun u => (∫ s in Ioi b, w s) - ∫ s in b..u, wi s) (-w t) t := by
      simpa only [Pi.sub_apply, wi, Set.indicator_of_mem htb, zero_sub] using hp
    exact hp'.congr_of_eventuallyEq hlocal
  have hexp : HasDerivAt (fun u : ℝ => τ⁻¹ * Real.exp (u/τ))
      (τ⁻¹ * (Real.exp (t/τ) * τ⁻¹)) t := by
    have h := (Real.hasDerivAt_exp (t/τ)).comp t ((hasDerivAt_id t).div_const τ)
    simpa only [Function.comp_def, id_eq, one_div] using h.const_mul τ⁻¹
  have hprod := hexp.mul hdertail
  have havg : HasDerivAt (fun u => τ⁻¹ * ∫ s in Ioi u, f s * Real.exp ((u-s)/τ))
      ((τ⁻¹ * (Real.exp (t/τ) * τ⁻¹)) * (∫ s in Ioi t, w s) +
        (τ⁻¹ * Real.exp (t/τ)) * (-w t)) t := by
    apply hprod.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall hfactor
  convert havg using 1
  rw [hfactor]
  have hcancel : Real.exp (t/τ) * Real.exp (-t/τ) = 1 := by
    rw [← Real.exp_add, show t/τ + -t/τ = 0 by ring, Real.exp_zero]
  have hft : Real.exp (t/τ) * w t = f t := by
    dsimp only [w]
    calc
      _ = f t * (Real.exp (t/τ) * Real.exp (-t/τ)) := by ring
      _ = f t := by rw [hcancel, mul_one]
  rw [← hft]
  have hτne : τ ≠ 0 := ne_of_gt hτ
  field_simp
  ring


theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_forward_exponential_derivatives
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => τ⁻¹ * ∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ))
          ((τ⁻¹ * (∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ)) - q (x,t)) / τ) t ∧
        HasDerivAt (fun t => τ⁻¹ * ∫ s in Ioi t,
          (-lambda * q (x,s)) * Real.exp ((t-s)/τ))
          ((τ⁻¹ * (∫ s in Ioi t, (-lambda * q (x,s)) * Real.exp ((t-s)/τ)) -
            (-lambda * q (x,t))) / τ) t := by
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  have hsource1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have hsourceL := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsource1.2.1.1.1
  have hmL : AEStronglyMeasurable PLambda ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsourceL.2.1.1.1
  filter_upwards [hm1.prodMk_left, hmL.prodMk_left,
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx1 hxL hxball
  have hqmeas : AEStronglyMeasurable (fun s => q (x,s))
      (volume.restrict (Ioi d.bottom)) := by
    exact (hx1.const_mul lambda).sub hxL
  have hqbound : ∀ s ∈ Ioi d.bottom, |q (x,s)| ≤ 2 := by
    intro s hs
    have hz1 : (x,s) ∈ PParabolic.Capacity.continuation dOne := by
      change x ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < s
      exact ⟨hxball, hs⟩
    have hzL : (x,s) ∈ PParabolic.Capacity.continuation dLambda := by
      change x ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < s
      exact ⟨hxball, hs⟩
    have hb1 := hsource1.2.2.1 ⟨(x,s), hz1⟩
    have hbL := hsourceL.2.2.1 ⟨(x,s), hzL⟩
    change 0 ≤ POne (x,s) ∧ POne (x,s) ≤ 1 at hb1
    change 0 ≤ PLambda (x,s) ∧ PLambda (x,s) ≤ lambda at hbL
    have hlp0 : 0 ≤ lambda * POne (x,s) := mul_nonneg hlambda.1.le hb1.1
    have hlp1 : lambda * POne (x,s) ≤ lambda := by
      nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr hb1.2)]
    dsimp only [q]
    apply abs_le.mpr
    constructor <;> nlinarith [hlambda.2, hbL.1, hbL.2, hlp0, hlp1]
  have hiq := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hqmeas hqbound
  have hi1 : IntegrableOn (fun s => (-lambda * q (x,s)) * Real.exp (-s/τ))
      (Ioi d.bottom) := by
    have heq : (fun s => (-lambda * q (x,s)) * Real.exp (-s/τ)) =
        (fun s => -lambda * (q (x,s) * Real.exp (-s/τ))) := by
      funext s
      ring
    rw [heq]
    exact hiq.const_mul (-lambda)
  filter_upwards [PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt hτ hiq,
    PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt hτ hi1] with t htq ht1
  exact ⟨htq, ht1⟩


private theorem compactPotential_height_truncated_forward_derivatives {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z) / τ)
    (∀ x t, τ⁻¹ * (∫ s in Ioi t, (-lambda * q (x,s)) * Real.exp ((t-s)/τ)) =
      -lambda * avg (x,t)) ∧
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => avg (x,t)) ((avg (x,t) - q (x,t)) / τ) t ∧
        HasDerivAt (fun t => v (x,t)) (D (x,t)) t ∧
        HasDerivAt (fun t => -lambda * v (x,t)) (-lambda * D (x,t)) t := by
  dsimp only
  constructor
  · intro x t
    exact PParabolic.Capacity.Internal.Necessity.forward_exponential_const_mul _ (-lambda) τ t
  · have hder := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_forward_exponential_derivatives
      hn p hp d lambda hlambda hτ
    dsimp only at hder
    filter_upwards [hder] with x hx
    filter_upwards [hx] with t ht
    have hθt : HasDerivAt θ (deriv θ t) t :=
      (hθ.differentiable (by simp) t).hasDerivAt
    have hv := hθt.mul ht.1
    exact ⟨ht.1, hv, hv.const_mul (-lambda)⟩

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual forward tests have their exact section derivatives and the
finite-slab Lp and L2 time regularity needed for temporal approximation. -/
private theorem compactPotential_height_forward_time_source_facts
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    (∀ x t, avgOne (x,t) = -lambda * avg (x,t)) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
        HasDerivAt (fun t => v (x,t)) (D (x,t)) t ∧
        HasDerivAt (fun t => θ t * avgOne (x,t))
          (deriv θ t * avgOne (x,t) + θ t * ((avgOne (x,t)-(-lambda*q (x,t)))/τ)) t) ∧
    (MemLp v p.q (volume.restrict Q) ∧ MemLp v 2 (volume.restrict Q) ∧
      MemLp D 2 (volume.restrict Q)) ∧
    (MemLp (fun z => θ z.2 * avgOne z) p.q (volume.restrict Q) ∧
      MemLp (fun z => θ z.2 * avgOne z) 2 (volume.restrict Q) ∧
      MemLp (fun z => deriv θ z.2 * avgOne z +
        θ z.2 * ((avgOne z-(-lambda*q z))/τ)) 2 (volume.restrict Q)) := by
  have hcut := compactPotential_height_forward_cutoff_memLp hn p hp d lambda hlambda hτ a c hba θ hθ hcθ
  have hder := compactPotential_height_truncated_forward_derivatives hn p hp d lambda hlambda hτ θ hθ
  dsimp only at hcut hder ⊢
  refine ⟨hder.1, ?_, hcut.1, hcut.2⟩
  filter_upwards [hder.2] with x hx
  filter_upwards [hx] with t ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  convert ht.2.2 using 1
  · funext s
    rw [hder.1 x s]
    ring
  · rw [hder.1 x t]
    ring

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A compact time cutoff inside a finite interval provides the precise
interior time-support condition used by ball-slab approximation. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.cutoff_exists_interior_time_support {n : ℕ} (b T : ℝ) (hbt : b < T)
    (θ : ℝ → ℝ) (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b T)
    (u : PParabolic.Space n × ℝ → ℝ) :
    ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ z : PParabolic.Space n × ℝ, z.2 ∉ Icc a c → θ z.2 * u z = 0 := by
  by_cases hne : (tsupport θ).Nonempty
  · obtain ⟨lo,hlo,hmin⟩ := hcθ.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨hi,hhi,hmax⟩ := hcθ.exists_isMaxOn hne continuous_id.continuousOn
    have hb : b < lo := (hsθ hlo).1
    have hT : hi < T := (hsθ hhi).2
    have hlohi : lo ≤ hi := hmin hhi
    let a : ℝ := (b+lo)/2
    let c : ℝ := (hi+T)/2
    have hba : b < a := by dsimp [a]; linarith
    have hac : a < c := by dsimp [a,c]; linarith
    have hcT : c < T := by dsimp [c]; linarith
    have hsupport : tsupport θ ⊆ Icc a c := by
      intro t ht
      have hlot : lo ≤ t := hmin ht
      have hthi : t ≤ hi := hmax ht
      constructor <;> dsimp [a,c] <;> linarith
    refine ⟨a,c,hba,hac,hcT,?_⟩
    intro z hz
    have hnot : z.2 ∉ tsupport θ := fun h => hz (hsupport h)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  · let a : ℝ := (2*b+T)/3
    let c : ℝ := (b+2*T)/3
    have hba : b < a := by dsimp [a]; linarith
    have hac : a < c := by dsimp [a,c]; linarith
    have hcT : c < T := by dsimp [c]; linarith
    refine ⟨a,c,hba,hac,hcT,?_⟩
    intro z _hz
    have hnot : z.2 ∉ tsupport θ := fun h => hne ⟨z.2,h⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Both actual truncated forward tests share a finite essential bound
on the source ball slab. -/
private theorem compactPotential_height_forward_cutoff_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict Q,
      |θ z.2 * avg z| ≤ M ∧ |θ z.2 * avgOne z| ≤ M := by
  dsimp only
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  have hC0 : 0 ≤ C := (norm_nonneg (θ 0)).trans (hC (mem_range_self 0))
  refine ⟨C*lambda,mul_nonneg hC0 hlambda.1.le,?_⟩
  have hbx := compactPotential_height_forward_averages_abs_le hn p hp d lambda hlambda hτ
  dsimp only at hbx
  have hh := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (PParabolic.euclideanBall d.radius)) (ν := volume.restrict (Ioo a c))).ae hbx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hh
  filter_upwards [hh,ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo)] with z hz hzQ
  have hb := hz z.2 (hba.trans hzQ.2.1)
  have ht : |θ z.2| ≤ C := by simpa only [Real.norm_eq_abs] using hC (mem_range_self z.2)
  constructor <;> rw [abs_mul]
  · exact mul_le_mul ht hb.1 (abs_nonneg _) hC0
  · exact mul_le_mul ht hb.2 (abs_nonneg _) hC0

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem absolutelyContinuousOnInterval_of_eqOn {f g : ℝ → ℝ} {a c : ℝ}
    (hfg : EqOn f g (uIcc a c)) (hg : AbsolutelyContinuousOnInterval g a c) :
    AbsolutelyContinuousOnInterval f a c := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ,hδ,hδp⟩ := hg ε hε
  refine ⟨δ,hδ,?_⟩
  intro E hE hsum
  have heq : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) =
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfg (hE.1 i hi).1, hfg (hE.1 i hi).2]
  rw [heq]
  exact hδp E hE hsum

/-- The literal exponential future average is absolutely continuous on
every compact time interval lying above the data bottom. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_absolutelyContinuousOnInterval
    {f : ℝ → ℝ} {τ b a c : ℝ} (_hτ : 0 < τ) (hba : b < a) (hac : a < c)
    (hf : IntegrableOn (fun s => f s * Real.exp (-s/τ)) (Ioi b)) :
    AbsolutelyContinuousOnInterval
      (fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)) a c := by
  let w : ℝ → ℝ := fun s => f s * Real.exp (-s/τ)
  let wi : ℝ → ℝ := (Ioi b).indicator w
  have hwi : Integrable wi volume := hf.integrable_indicator measurableSet_Ioi
  have htail (u : ℝ) (hu : b < u) :
      (∫ s in Ioi u, w s) = (∫ s in Ioi b, w s) - ∫ s in b..u, wi s := by
    have hdis : Disjoint (Ioc b u) (Ioi u) := by
      simp only [Set.disjoint_left, mem_Ioc, mem_Ioi]
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy
    have hsplit := setIntegral_union hdis measurableSet_Ioi
      (hf.mono_set (by intro x hx; exact hx.1))
      (hf.mono_set (by intro x hx; exact lt_trans hu hx))
    rw [Ioc_union_Ioi_eq_Ioi hu.le] at hsplit
    have hi : (∫ s in b..u, wi s) = ∫ s in Ioc b u, w s := by
      rw [intervalIntegral.integral_of_le hu.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp [wi, hs.1]
    rw [hi]
    linarith
  have hfactor (u : ℝ) :
      τ⁻¹ * (∫ s in Ioi u, f s * Real.exp ((u-s)/τ)) =
        τ⁻¹ * Real.exp (u/τ) * (∫ s in Ioi u, w s) := by
    have heq (s : ℝ) : f s * Real.exp ((u-s)/τ) =
        Real.exp (u/τ) * w s := by
      dsimp only [w]
      rw [show (u-s)/τ = u/τ + (-s/τ) by ring, Real.exp_add]
      ring
    simp_rw [heq, integral_const_mul]
    ring
  have hbc : b < c := hba.trans hac
  have hprim : AbsolutelyContinuousOnInterval (fun t => ∫ s in b..t, wi s) b c :=
    (hwi.intervalIntegrable (a := b) (b := c)).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => ∫ s in Ioi b, w s) b c :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => ∫ s in Ioi b, w s)).contDiffOn.absolutelyContinuousOnInterval
  have hexp : ContDiff ℝ 1 (fun t : ℝ => τ⁻¹ * Real.exp (t/τ)) := by fun_prop
  have hF : AbsolutelyContinuousOnInterval
      (fun t => τ⁻¹ * Real.exp (t/τ) * ((∫ s in Ioi b, w s) - ∫ s in b..t, wi s)) b c := by
    exact hexp.contDiffOn.absolutelyContinuousOnInterval.mul (hconst.sub hprim)
  have hsub : uIcc a c ⊆ uIcc b c := by
    rw [uIcc_of_le hac.le, uIcc_of_le hbc.le]
    intro t ht
    exact ⟨hba.le.trans ht.1,ht.2⟩
  apply Wiener.Necessity.absolutelyContinuousOnInterval_of_eqOn _ (hF.mono hsub)
  intro t ht
  have ht' : b < t := hba.trans_le ((uIcc_of_le hac.le) ▸ ht).1
  dsimp only
  rw [hfactor, htail t ht']

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The literal forward average, multiplied by a smooth time cutoff, has
the expected distributional time derivative on a later finite interval. -/
private theorem forward_exponential_cutoff_integral_parts
    {f : ℝ → ℝ} {τ b a c : ℝ} (hτ : 0 < τ) (hba : b < a) (hac : a < c)
    (hf : IntegrableOn (fun s => f s * Real.exp (-s/τ)) (Ioi b))
    (θ φ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsφ : tsupport φ ⊆ Ioo a c) :
    let avg : ℝ → ℝ := fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)
    (∫ t in Ioo a c, (θ t * avg t) * deriv φ t) =
      -(∫ t in Ioo a c,
        (deriv θ t * avg t + θ t * ((avg t-f t)/τ)) * φ t) := by
  dsimp only
  let avg : ℝ → ℝ := fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)
  let v : ℝ → ℝ := fun t => θ t * avg t
  let D : ℝ → ℝ := fun t => deriv θ t * avg t + θ t * ((avg t-f t)/τ)
  have havgAC : AbsolutelyContinuousOnInterval avg a c :=
    PParabolic.Capacity.Internal.Necessity.forward_exponential_absolutelyContinuousOnInterval hτ hba hac hf
  have hθAC : AbsolutelyContinuousOnInterval θ a c :=
    (hθ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hφAC : AbsolutelyContinuousOnInterval φ a c :=
    (hφ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hvAC : AbsolutelyContinuousOnInterval v a c := hθAC.mul havgAC
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hsφ ha).1.false)
  have hφc : φ c = 0 := image_eq_zero_of_notMem_tsupport (fun hc => (hsφ hc).2.false)
  have hparts := hvAC.integral_mul_deriv_eq_deriv_mul hφAC
  rw [hφa,hφc,mul_zero,mul_zero,sub_self,zero_sub] at hparts
  rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo] at hparts
  have hsub : Ioo a c ⊆ Ioi b := fun t ht => hba.trans ht.1
  have hder := (PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt hτ hf).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hsub))
  have hD : (fun t => deriv v t * φ t) =ᵐ[volume.restrict (Ioo a c)]
      fun t => D t * φ t := by
    filter_upwards [hder] with t ht
    have hθt : HasDerivAt θ (deriv θ t) t :=
      (hθ.differentiable (by simp) t).hasDerivAt
    have hv := hθt.mul ht
    have hv' : HasDerivAt v (D t) t := by
      simpa only [v,D,avg,Pi.mul_apply] using! hv
    change deriv v t * φ t = D t * φ t
    rw [hv'.deriv]
  have heq : (∫ t in Ioo a c, deriv v t * φ t) =
      ∫ t in Ioo a c, D t * φ t := integral_congr_ae hD
  rw [heq] at hparts
  exact hparts

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Fiberwise exponential integration by parts lifts to the actual compact
space-time test when the two resulting fields are L2 on the slab. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.forward_exponential_cutoff_spacetime_parts
    {n : ℕ} (B : Set (PParabolic.Space n)) (b a c τ : ℝ)
    (hτ : 0 < τ) (hba : b < a) (hac : a < c)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hweighted : ∀ᵐ x ∂volume.restrict B,
      IntegrableOn (fun s => q (x,s) * Real.exp (-s/τ)) (Ioi b))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ B ×ˢ Ioo a c) :
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    MemLp v 2 (volume.restrict Q) → MemLp D 2 (volume.restrict Q) →
      (∫ z in Q, v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) = -(∫ z in Q, D z * φ z) := by
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let D : PParabolic.Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  intro hv hD
  have hφ2 : MemLp φ 2 (volume.restrict Q) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hcφ).restrict Q
  have hφt2 : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) 2 (volume.restrict Q) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ 2 volume).restrict Q
  have hI1 : Integrable (fun z => v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) (volume.restrict Q) :=
    hv.integrable_mul hφt2
  have hI2 : Integrable (fun z => D z * φ z) (volume.restrict Q) :=
    hD.integrable_mul hφ2
  have hmeasure : volume.restrict Q = (volume.restrict B).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure] at hI1 hI2 ⊢
  rw [integral_prod _ hI1, integral_prod _ hI2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hweighted] with x hx
  have hsφx : tsupport (fun t => φ (x,t)) ⊆ Ioo a c := by
    have hsub : tsupport (fun t => φ (x,t)) ⊆
        (fun t => (x,t)) ⁻¹' tsupport φ := by
      apply closure_minimal _ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
      intro t ht
      exact subset_tsupport φ ht
    exact fun t ht => (hsφ (hsub ht)).2
  have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (x,t)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hp := Wiener.Necessity.forward_exponential_cutoff_integral_parts hτ hba hac hx θ
    (fun t => φ (x,t)) hθ hφx hsφx
  simpa only [v,D,avg,Pi.neg_apply,
    PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x] using hp

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Both actual cutoff forward tests satisfy the weak time identities on
the source ball slab, with their literal derivative fields. -/
private theorem compactPotential_height_forward_cutoff_weak_time_identities
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c) (hac : a < c) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    (∫ z in Q, (θ z.2 * avg z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      -(∫ z in Q, (deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)) * φ z) ∧
    (∫ z in Q, (θ z.2 * avgOne z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      -(∫ z in Q, (deriv θ z.2 * avgOne z +
        θ z.2 * ((avgOne z-(-lambda*q z))/τ)) * φ z) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  have hsource1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have hsourceL := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsource1.2.1.1.1
  have hmL : AEStronglyMeasurable PLambda ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact hsourceL.2.1.1.1
  have hqbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
  dsimp only at hqbound
  have hw : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      IntegrableOn (fun s => q (x,s) * Real.exp (-s/τ)) (Ioi d.bottom) ∧
      IntegrableOn (fun s => (-lambda*q (x,s)) * Real.exp (-s/τ)) (Ioi d.bottom) := by
    filter_upwards [hm1.prodMk_left, hmL.prodMk_left,
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx1 hxL hxball
    have hqmeas : AEStronglyMeasurable (fun s => q (x,s))
        (volume.restrict (Ioi d.bottom)) := (hx1.const_mul lambda).sub hxL
    have hq (s : ℝ) (hs : s ∈ Ioi d.bottom) : |q (x,s)| ≤ lambda :=
      hqbound (x,s) ⟨hxball,hs⟩
    have hi := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hqmeas hq
    refine ⟨hi, ?_⟩
    have heq : (fun s => (-lambda*q (x,s)) * Real.exp (-s/τ)) =
        (fun s => -lambda * (q (x,s) * Real.exp (-s/τ))) := by
      funext s
      ring
    rw [heq]
    exact hi.const_mul (-lambda)
  have hcut := compactPotential_height_forward_cutoff_memLp hn p hp d lambda hlambda hτ a c hba θ hθ hcθ
  dsimp only at hcut
  have h1 := PParabolic.Capacity.Internal.Necessity.forward_exponential_cutoff_spacetime_parts (PParabolic.euclideanBall d.radius)
    d.bottom a c τ hτ hba hac q (hw.mono fun _ h => h.1) θ hθ φ hφ hcφ hsφ
    hcut.1.2.1 hcut.1.2.2
  have h2 := PParabolic.Capacity.Internal.Necessity.forward_exponential_cutoff_spacetime_parts (PParabolic.euclideanBall d.radius)
    d.bottom a c τ hτ hba hac (fun z => -lambda*q z) (hw.mono fun _ h => h.2)
    θ hθ φ hφ hcφ hsφ hcut.2.2.1 hcut.2.2.2
  exact ⟨h1,h2⟩

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual truncated forward tests have their literal time derivatives,
finite-slab integrability, bounds, interior time support and weak time identities. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (a c : ℝ) (hba : d.bottom < a)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hac : a < c) (hsθ : tsupport θ ⊆ Ioo a c) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, (-lambda * q (z.1,s)) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    (∀ x t, avgOne (x,t) = -lambda * avg (x,t)) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
        HasDerivAt (fun t => v (x,t)) (D (x,t)) t ∧
        HasDerivAt (fun t => θ t * avgOne (x,t))
          (deriv θ t * avgOne (x,t) + θ t * ((avgOne (x,t)-(-lambda*q (x,t)))/τ)) t) ∧
    (MemLp v p.q (volume.restrict Q) ∧ MemLp v 2 (volume.restrict Q) ∧
      MemLp D 2 (volume.restrict Q)) ∧
    (MemLp (fun z => θ z.2 * avgOne z) p.q (volume.restrict Q) ∧
      MemLp (fun z => θ z.2 * avgOne z) 2 (volume.restrict Q) ∧
      MemLp (fun z => deriv θ z.2 * avgOne z +
        θ z.2 * ((avgOne z-(-lambda*q z))/τ)) 2 (volume.restrict Q)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict Q,
      |v z| ≤ M ∧ |θ z.2 * avgOne z| ≤ M) ∧
    (∃ a' c' : ℝ, a < a' ∧ a' < c' ∧ c' < c ∧
      ∀ z : PParabolic.Space n × ℝ, z.2 ∉ Icc a' c' →
        v z = 0 ∧ θ z.2 * avgOne z = 0) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      (∫ z in Q, v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) = -(∫ z in Q, D z * φ z) ∧
      (∫ z in Q, (θ z.2 * avgOne z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in Q, (deriv θ z.2 * avgOne z +
          θ z.2 * ((avgOne z-(-lambda*q z))/τ)) * φ z)) := by
  have htime := Wiener.Necessity.compactPotential_height_forward_time_source_facts hn p hp d lambda hlambda hτ a c hba θ hθ hcθ
  have hbnd := Wiener.Necessity.compactPotential_height_forward_cutoff_bound hn p hp d lambda hlambda hτ a c hba θ hθ hcθ
  obtain ⟨a',c',haa,hac',hc'c,hs⟩ :=
    PParabolic.Capacity.Internal.Necessity.cutoff_exists_interior_time_support a c hac θ hcθ hsθ (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
  dsimp only at htime hbnd ⊢
  refine ⟨htime.1,htime.2.1,htime.2.2.1,htime.2.2.2,hbnd,?_,?_⟩
  · refine ⟨a',c',haa,hac',hc'c,?_⟩
    intro z hz
    have hzero : θ z.2 = 0 := by
      have hh := hs (0,z.2) hz
      simpa only [mul_one] using hh
    simp only [hzero,zero_mul,and_self]
  · intro φ hφ hcφ hsφ
    exact Wiener.Necessity.compactPotential_height_forward_cutoff_weak_time_identities
      hn p hp d lambda hlambda hτ a c hba θ hθ hcθ φ hφ hcφ hsφ hac

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem hcf1j_pointwiseBalayage_mono_of_obstacle {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, ψ₁ z ≤ ψ₂ z) (z : PParabolic.Space n × ℝ) :
    PParabolic.balayage p R b ψ₁ z ≤
      PParabolic.balayage p R b ψ₂ z := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hred (y : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁ y ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₂ y := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁, v.val y) ≤ _
    apply le_iInf
    intro v
    apply iInf_le_of_le
      (⟨v.val, v.property.1, fun q hq =>
        ⟨(v.property.2 q hq).1,
          (EReal.coe_le_coe_iff.mpr (hψ q)).trans (v.property.2 q hq).2⟩⟩ :
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁)
    exact le_rfl
  change PParabolic.Analysis.Comparison.lowerRegularization U
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁) z ≤ _
  apply iSup_le
  intro r
  apply le_iSup_of_le r
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply le_iInf
  intro y
  exact (iInf_le _ y).trans (hred y.val)

/-- Assuming the one-box contact and top-tube property `hBoxContact` and the
Riesz representation and uniqueness hypotheses `_hμRiesz` and `_hμUnique`,
the balayage of a containing compact set with the same ball, bottom, and height
has the stated contact and continuity properties. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_actual_source_top_tube_from_box_contact
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (e : PParabolic.CapacityDatum n)
    (x0 : PParabolic.Space n) (r s T : ℝ) (_hr : 0 < r)
    (C : Set (PParabolic.Space n))
    (_hC : C = Set.pi Set.univ (fun i : Fin n => Set.Icc (x0 i) (x0 i + r)))
    (hbs : e.bottom < s) (hsT : s < T) (_hTtop : T < e.top)
    (hset : e.compactSet = C ×ˢ Icc s T)
    (hsubset : e.compactSet ⊆ d.compactSet)
    (hR : e.radius = d.radius) (hb : e.bottom = d.bottom)
    (ha : e.height = d.height)
    (μ : Measure (PParabolic.Capacity.continuation e))
    (_hμRiesz : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ))
    (_hμUnique : ∀ ν : Measure (PParabolic.Capacity.continuation e), IsLocallyFiniteMeasure ν →
      Measure.Regular ν →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂ν) → ν = μ)
    (hBoxContact :
      (∀ x ∈ C,
        ∀ t ∈ Ioc s T,
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        C ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
            e.height-ε ≤
              (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
            (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ Set.singleton T)) = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
      C ⊆ N ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          d.height-ε ≤
            (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) (x,t)).toReal ∧
          (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) (x,t)).toReal ≤ d.height := by
  intro ε hε
  obtain ⟨N,hNopen,hCN,δ,hδ,hTube⟩ := hBoxContact.2.1 ε hε
  have hbottomT : d.bottom < T := by rw [← hb]; exact hbs.trans hsT
  let δ' := min δ ((T-d.bottom)/2)
  have hδ' : 0 < δ' := by
    dsimp [δ']
    positivity
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'gap : δ' ≤ (T-d.bottom)/2 := min_le_right _ _
  let N' := N ∩ PParabolic.euclideanBall d.radius
  have hN'open : IsOpen N' := hNopen.inter (PParabolic.Analysis.isOpen_euclideanBall d.radius)
  have hCN' : C ⊆ N' := by
    intro x hx
    refine ⟨hCN hx, ?_⟩
    have hxs : (x,s) ∈ e.compactSet := by
      rw [hset]
      exact ⟨hx, ⟨le_rfl, hsT.le⟩⟩
    have hxe := e.subset hxs
    change x ∈ PParabolic.euclideanBall e.radius ∧ e.bottom < s ∧ s < e.top at hxe
    simpa only [hR] using hxe.1
  refine ⟨N',hN'open,hCN',δ',hδ',?_⟩
  intro x hx t ht
  have htOrig : t ∈ Ioo (T-δ) (T+δ) := by
    constructor
    · have hleft : T-δ ≤ T-δ' := by linarith [hδ'δ]
      exact lt_of_le_of_lt hleft ht.1
    · have hright : T+δ' ≤ T+δ := by linarith [hδ'δ]
      exact ht.2.trans_le hright
  have htAbove : d.bottom < t := by
    have hmid : d.bottom < (T+d.bottom)/2 := by linarith [hbottomT]
    have hmid' : (T+d.bottom)/2 ≤ T-δ' := by
      dsimp [δ'] at hδ'gap
      linarith
    exact (lt_of_lt_of_le hmid hmid').trans ht.1
  have hz : (x,t) ∈ PParabolic.Capacity.continuation d := by
    change x ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < t
    exact ⟨hx.2,htAbove⟩
  have hzE : (x,t) ∈ PParabolic.Capacity.continuation e := by
    change x ∈ PParabolic.euclideanBall e.radius ∧ e.bottom < t
    refine ⟨?_, ?_⟩
    · simpa only [hR] using hx.2
    · rw [hb]
      exact htAbove
  have hobs : ∀ z, PParabolic.Capacity.obstacle e z ≤ PParabolic.Capacity.obstacle d z := by
    intro z
    by_cases hzBox : z ∈ e.compactSet
    · have hzFull : z ∈ d.compactSet := hsubset hzBox
      simp [PParabolic.Capacity.obstacle,hzBox,hzFull,ha]
    · by_cases hzFull : z ∈ d.compactSet
      · simp [PParabolic.Capacity.obstacle,hzBox,hzFull,d.height_pos.le]
      · simp [PParabolic.Capacity.obstacle,hzBox,hzFull]
  have hmono := Wiener.Necessity.hcf1j_pointwiseBalayage_mono_of_obstacle p d.radius d.bottom
    (PParabolic.Capacity.obstacle e) (PParabolic.Capacity.obstacle d) hobs (x,t)
  · have hbE := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p e).2.2.2.1 ⟨(x,t),hzE⟩
    have hbD := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨(x,t),hz⟩
    have hEcoe : (((PParabolic.balayage p e.radius e.bottom
        (PParabolic.Capacity.obstacle e) (x,t)).toReal : ℝ) : EReal) =
        PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) (x,t) := by
      exact EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top e.height) hbE.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbE.1))
    have hDcoe : (((PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal : ℝ) : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) := by
      exact EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hbD.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbD.1))
    have hEeq : PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle e) (x,t) =
        ((PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal : EReal) := by
      simpa only [hR,hb] using hEcoe.symm
    have hreal :
        (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤
        (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) (x,t)).toReal := by
      rw [hEeq, ← hDcoe] at hmono
      exact EReal.coe_le_coe_iff.mp hmono
    have hupper :
        (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) (x,t)).toReal ≤ d.height := by
      apply EReal.coe_le_coe_iff.mp
      rw [hDcoe]
      exact hbD.2
    have hlower := (hTube x hx.1 t htOrig).1.trans hreal
    exact ⟨by simpa only [ha] using hlower,hupper⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem compactPotential_continuousAt_of_contact {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d)
    (hcontact : (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) z).toReal = d.height) :
    ContinuousAt (fun y => (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) y).toReal) z := by
  let U := PParabolic.Capacity.continuation d
  let V := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun y => (V y).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hsuper := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p (Or.inr hp) d).1
  have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1
  have hcoe (y : PParabolic.Space n × ℝ) (hy : y ∈ U) : (P y : EReal) = V y := by
    have hyb := hb ⟨y,hy⟩
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hyb.2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hyb.1)
  have hcontact' : P z = d.height := hcontact
  have hzcoe : V z = (d.height : EReal) := by
    rw [← hcoe z hz, hcontact']
  have hupper (y : PParabolic.Space n × ℝ) (hy : y ∈ U) : P y ≤ d.height := by
    have hyb := hb ⟨y,hy⟩
    exact EReal.coe_le_coe_iff.mp (by rw [hcoe y hy]; exact hyb.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change ∀ᶠ y in 𝓝 z, dist (P y) (P z) < ε
  have hlsc := (lowerSemicontinuousWithinAt_iff.mp (hsuper.1 z hz))
    ((d.height-ε : ℝ) : EReal) (by
      change ((d.height-ε : ℝ) : EReal) < V z
      rw [hzcoe]
      exact EReal.coe_lt_coe_iff.mpr (by linarith))
  have hUnh : U ∈ 𝓝 z := hU.mem_nhds hz
  rw [nhdsWithin_eq_nhds.mpr hUnh] at hlsc
  change ∀ᶠ y in 𝓝 z, ((d.height-ε : ℝ) : EReal) < V y at hlsc
  filter_upwards [hlsc,hUnh] with y hy hyU
  have hlow : d.height-ε < P y := EReal.coe_lt_coe_iff.mp (by
    rw [hcoe y hyU]
    exact hy)
  have hhi := hupper y hyU
  rw [Real.dist_eq, hcontact', abs_lt]
  constructor <;> linarith


/-- Assuming the contact property `hBoxContact` and the stated Riesz
representation and uniqueness hypotheses `_hμRiesz` and `_hμUnique`, contact
and continuity hold at the top of the box for the containing-source potential. -/
private theorem compactPotential_actual_source_top_contact_continuous
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (e : PParabolic.CapacityDatum n)
    (x0 : PParabolic.Space n) (r s T : ℝ) (_hr : 0 < r)
    (C : Set (PParabolic.Space n))
    (_hC : C = Set.pi Set.univ (fun i : Fin n => Set.Icc (x0 i) (x0 i + r)))
    (hbs : e.bottom < s) (hsT : s < T) (_hTtop : T < e.top)
    (hset : e.compactSet = C ×ˢ Icc s T)
    (hsubset : e.compactSet ⊆ d.compactSet)
    (hR : e.radius = d.radius) (hb : e.bottom = d.bottom)
    (ha : e.height = d.height)
    (μ : Measure (PParabolic.Capacity.continuation e))
    (_hμRiesz : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ))
    (_hμUnique : ∀ ν : Measure (PParabolic.Capacity.continuation e), IsLocallyFiniteMeasure ν →
      Measure.Regular ν →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂ν) → ν = μ)
    (hBoxContact :
      (∀ x ∈ C,
        ∀ t ∈ Ioc s T,
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        C ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
            e.height-ε ≤
              (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
            (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ Set.singleton T)) = 0) :
    ∀ x ∈ C,
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,T)).toReal = d.height ∧
      ContinuousAt (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) (x,T) := by
  have htube := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_source_top_tube_from_box_contact
    _hn p _hp d e x0 r s T _hr C _hC hbs hsT _hTtop hset hsubset hR hb ha
    μ _hμRiesz _hμUnique hBoxContact
  intro x hx
  have hxs : (x,s) ∈ e.compactSet := by
    rw [hset]
    exact ⟨hx,⟨le_rfl,hsT.le⟩⟩
  have hxe := e.subset hxs
  change x ∈ PParabolic.euclideanBall e.radius ∧ e.bottom < s ∧ s < e.top at hxe
  have hxball : x ∈ PParabolic.euclideanBall d.radius := by simpa only [hR] using hxe.1
  have hbot : d.bottom < T := by rw [← hb]; exact hbs.trans hsT
  have hz : (x,T) ∈ PParabolic.Capacity.continuation d := ⟨hxball,hbot⟩
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hup : P (x,T) ≤ d.height :=
    (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz _hn p (Or.inr _hp) d).2.2.1 ⟨(x,T),hz⟩ |>.2
  have hge : d.height ≤ P (x,T) := by
    by_contra h
    have hlt : P (x,T) < d.height := lt_of_not_ge h
    let ε := (d.height - P (x,T))/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N,_hNo,hCN,δ,hδ,hN⟩ := htube ε hε
    have htime : T ∈ Ioo (T-δ) (T+δ) := by constructor <;> linarith
    have hlower := (hN x (hCN hx) T htime).1
    change d.height-ε ≤ P (x,T) at hlower
    dsimp [ε] at hlower
    linarith
  have heq : P (x,T) = d.height := le_antisymm hup hge
  exact ⟨heq,compactPotential_continuousAt_of_contact _hn p _hp d (x,T) hz heq⟩

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming `hBoxContact`, `_hμRiesz`, and `_hμUnique`, contact and continuity
hold on the closed spatial faces and through the top for the containing-source
potential. -/
private theorem compactPotential_actual_source_box_contact_continuous
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (e : PParabolic.CapacityDatum n)
    (x0 : PParabolic.Space n) (r s T : ℝ) (_hr : 0 < r)
    (C : Set (PParabolic.Space n))
    (_hC : C = Set.pi Set.univ (fun i : Fin n => Set.Icc (x0 i) (x0 i + r)))
    (hbs : e.bottom < s) (hsT : s < T) (_hTtop : T < e.top)
    (hset : e.compactSet = C ×ˢ Icc s T)
    (hsubset : e.compactSet ⊆ d.compactSet)
    (hR : e.radius = d.radius) (hb : e.bottom = d.bottom)
    (ha : e.height = d.height)
    (μ : Measure (PParabolic.Capacity.continuation e))
    (_hμRiesz : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ))
    (_hμUnique : ∀ ν : Measure (PParabolic.Capacity.continuation e), IsLocallyFiniteMeasure ν →
      Measure.Regular ν →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂ν) → ν = μ)
    (hBoxContact :
      (∀ x ∈ C,
        ∀ t ∈ Ioc s T,
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        C ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
            e.height-ε ≤
              (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
            (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ Set.singleton T)) = 0) :
    ∀ x ∈ C, ∀ t ∈ Ioc s T,
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height ∧
      ContinuousAt (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) (x,t) := by
  have hobs : ∀ z, PParabolic.Capacity.obstacle e z ≤ PParabolic.Capacity.obstacle d z := by
    intro z
    by_cases hzBox : z ∈ e.compactSet
    · have hzFull : z ∈ d.compactSet := hsubset hzBox
      simp [PParabolic.Capacity.obstacle,hzBox,hzFull,ha]
    · by_cases hzFull : z ∈ d.compactSet
      · simp [PParabolic.Capacity.obstacle,hzBox,hzFull,d.height_pos.le]
      · simp [PParabolic.Capacity.obstacle,hzBox,hzFull]
  intro x hx t ht
  have hxs : (x,s) ∈ e.compactSet := by
    rw [hset]
    exact ⟨hx,⟨le_rfl,hsT.le⟩⟩
  have hxe := e.subset hxs
  change x ∈ PParabolic.euclideanBall e.radius ∧ e.bottom < s ∧ s < e.top at hxe
  have hxball : x ∈ PParabolic.euclideanBall d.radius := by simpa only [hR] using hxe.1
  have hbot : d.bottom < t := by rw [← hb]; exact hbs.trans ht.1
  have hz : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hxball,hbot⟩
  have hze : (x,t) ∈ PParabolic.Capacity.continuation e := by
    change x ∈ PParabolic.euclideanBall e.radius ∧ e.bottom < t
    exact ⟨hxe.1,hbs.trans ht.1⟩
  have hmono := hcf1j_pointwiseBalayage_mono_of_obstacle p d.radius d.bottom
    (PParabolic.Capacity.obstacle e) (PParabolic.Capacity.obstacle d) hobs (x,t)
  have hbE := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p e).2.2.2.1 ⟨(x,t),hze⟩
  have hbD := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨(x,t),hz⟩
  have hEcoe : (((PParabolic.balayage p e.radius e.bottom
      (PParabolic.Capacity.obstacle e) (x,t)).toReal : ℝ) : EReal) =
      PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) (x,t) := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top e.height) hbE.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbE.1))
  have hDcoe : (((PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) (x,t)).toReal : ℝ) : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hbD.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbD.1))
  have hEeq : PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle e) (x,t) =
      ((PParabolic.balayage p e.radius e.bottom
        (PParabolic.Capacity.obstacle e) (x,t)).toReal : EReal) := by
    simpa only [hR,hb] using hEcoe.symm
  have hreal : (PParabolic.balayage p e.radius e.bottom
      (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal := by
    rw [hEeq, ← hDcoe] at hmono
    exact EReal.coe_le_coe_iff.mp hmono
  have hupper : (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) (x,t)).toReal ≤ d.height := by
    apply EReal.coe_le_coe_iff.mp
    rw [hDcoe]
    exact hbD.2
  have hcontact := hBoxContact.1 x hx t ht
  have hge : d.height ≤ (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) (x,t)).toReal := by
    simpa only [hcontact,ha] using hreal
  have heq := le_antisymm hupper hge
  exact ⟨heq,compactPotential_continuousAt_of_contact _hn p _hp d (x,t) hz heq⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A source box contained in the actual compact source has compact-data
parameters inherited exactly from the containing source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_data {n : ℕ} (d : PParabolic.CapacityDatum n)
    (x0 : PParabolic.Space n) (r s T : ℝ)
    (hsub : (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T) ⊆
      d.compactSet) :
    ∃ e : PParabolic.CapacityDatum n,
      e.radius = d.radius ∧ e.bottom = d.bottom ∧ e.top = d.top ∧ e.height = d.height ∧
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T := by
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r))
  have hC : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  let e : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := d.height,
      compactSet := C ×ˢ Icc s T, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := d.height_pos,
      isCompact := hC.prod isCompact_Icc, subset := hsub.trans d.subset }
  exact ⟨e,rfl,rfl,rfl,rfl,rfl⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming the one-box contact property `hBoxContact`, a box contained in the
compact set has contact and continuity for the balayage of the containing data. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_contact_use
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ)
    (hr : 0 < r) (hbs : d.bottom < s) (hsT : s < T) (hTtop : T < d.top)
    (hsub : (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T) ⊆
      d.compactSet)
    (hBoxContact : ∀ e : PParabolic.CapacityDatum n,
      e.radius = d.radius → e.bottom = d.bottom → e.top = d.top → e.height = d.height →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
        ∀ t ∈ Ioc s T, (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ
        Set.singleton T)) = 0) :
    ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)), ∀ t ∈ Ioc s T,
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height ∧
      ContinuousAt (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) (x,t) := by
  obtain ⟨e,hR,hb,htop,ha,hset⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_data d x0 r s T hsub
  obtain ⟨μ,hμ,huniq⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) e).2.2.2.2
  have huniq' : ∀ ν : Measure (PParabolic.Capacity.continuation e), IsLocallyFiniteMeasure ν →
      Measure.Regular ν →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂ν) → ν = μ := by
    intro ν hνloc hνreg hνrep
    exact huniq ν ⟨hνloc,hνreg,hνrep⟩
  have hbox := hBoxContact e hR hb htop ha hset μ hμ
  have hsubset : e.compactSet ⊆ d.compactSet := by rw [hset]; exact hsub
  exact Wiener.Necessity.compactPotential_actual_source_box_contact_continuous hn p hp d e x0 r s T hr
    (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r))) rfl
    (by simpa only [hb] using hbs) hsT (by simpa only [htop] using hTtop)
    hset hsubset hR hb ha μ hμ huniq' hbox

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming `hBoxContact` gives the one-box contact and collar conclusions
from the Riesz data on each source cube, the finite union has contact on all
faces and tops and continuous spatial slices away from the bottom times. -/
private theorem compactPotential_finite_box_slice_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hBoxContact : ∀ j : Fin N, ∀ e : PParabolic.CapacityDatum n,
      e.radius = d.radius → e.bottom = d.bottom → e.top = d.top → e.height = d.height →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ×ˢ Icc (s j) (T j) →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))),
        ∀ t ∈ Ioc (s j) (T j), (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo ((T j)-δ) ((T j)+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ×ˢ
        Set.singleton (T j))) = 0) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    (∀ j, ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)),
      ∀ t ∈ Ioc (s j) (T j), P (x,t) = d.height ∧ ContinuousAt P (x,t)) ∧
    (∀ t, d.bottom < t → (∀ j, t ≠ s j) →
      ContinuousOn (fun x => P (x,t)) (PParabolic.euclideanBall d.radius)) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) ⊆
        d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hx0 (j : Fin N) : x0 j ∈ Set.pi Set.univ
      (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) := by
    intro i _hi
    exact ⟨le_rfl,by linarith [hr j]⟩
  have hbs (j : Fin N) : d.bottom < s j := by
    have hzS : (x0 j,s j) ∈
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) :=
      ⟨hx0 j,⟨le_rfl,(hst j).le⟩⟩
    have hz := d.subset (hsub j hzS)
    exact hz.2.1
  have hTtop (j : Fin N) : T j < d.top := by
    have hzT : (x0 j,T j) ∈
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) :=
      ⟨hx0 j,⟨(hst j).le,le_rfl⟩⟩
    have hz := d.subset (hsub j hzT)
    exact hz.2.2
  have hbox (j : Fin N) := PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_contact_use hn p hp d
    (x0 j) (r j) (s j) (T j) (hr j) (hbs j) (hst j) (hTtop j) (hsub j) (hBoxContact j)
  refine ⟨hbox,?_⟩
  intro t ht hne
  have hΩ : IsOpen (PParabolic.Capacity.continuation d) :=
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hOpen : IsOpen (PParabolic.Capacity.continuation d \ d.compactSet) := hΩ.sdiff d.isCompact.isClosed
  have hOff : ContinuousOn P (PParabolic.Capacity.continuation d \ d.compactSet) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.2.1.1
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hzΩ : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hx,ht⟩
  by_cases hzK : (x,t) ∈ d.compactSet
  · have hzK' : (x,t) ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      simpa only [← hK] using hzK
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzK'
    have htj : t ∈ Ioc (s j) (T j) :=
      ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hne j)),hj.2.2⟩
    have hAt : ContinuousAt P (x,t) := (hbox j x hj.1 t htj).2
    exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt
  · have hz : (x,t) ∈ PParabolic.Capacity.continuation d \ d.compactSet := ⟨hzΩ,hzK⟩
    have hAt : ContinuousAt P (x,t) := (hOff (x,t) hz).continuousAt (hOpen.mem_nhds hz)
    exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming the one-box Riesz and contact property `hBoxUniversal`, both
source heights have contact on every source box and spatial continuity away
from their bottom times. -/
private theorem compactPotential_height_pair_finite_box_slices
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hBoxUniversal : ∀ (e : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ),
      0 < r → e.bottom < s → s < T →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
        ∀ t ∈ Ioc s T, (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ
        Set.singleton T)) = 0) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    (∀ j, ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)),
      ∀ t ∈ Ioc (s j) (T j), POne (x,t) = 1 ∧ PLambda (x,t) = lambda ∧
        ContinuousAt POne (x,t) ∧ ContinuousAt PLambda (x,t)) ∧
    (∀ t, d.bottom < t → (∀ j, t ≠ s j) →
      ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) ∧
      ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius) ∧
      ContinuousOn (fun x => q (x,t)) (PParabolic.euclideanBall d.radius)) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) ⊆
        d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hx0 (j : Fin N) : x0 j ∈ Set.pi Set.univ
      (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) := by
    intro i _hi
    exact ⟨le_rfl,by linarith [hr j]⟩
  have hbs (j : Fin N) : d.bottom < s j := by
    have hzS : (x0 j,s j) ∈
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) :=
      ⟨hx0 j,⟨le_rfl,(hst j).le⟩⟩
    exact (d.subset (hsub j hzS)).2.1
  have h1 := compactPotential_finite_box_slice_continuous hn p hp dOne N x0 r s T hr hst
    (by simpa only [dOne] using hK) (by
      intro j e _hR hb _htop _ha hset μ hμ
      exact hBoxUniversal e (x0 j) (r j) (s j) (T j) (hr j)
        (by simpa only [hb,dOne] using hbs j) (hst j) hset μ hμ)
  have hL := compactPotential_finite_box_slice_continuous hn p hp dLambda N x0 r s T hr hst
    (by simpa only [dLambda] using hK) (by
      intro j e _hR hb _htop _ha hset μ hμ
      exact hBoxUniversal e (x0 j) (r j) (s j) (T j) (hr j)
        (by simpa only [hb,dLambda] using hbs j) (hst j) hset μ hμ)
  dsimp only at h1 hL
  constructor
  · intro j x hx t ht
    have hA := h1.1 j x hx t ht
    have hB := hL.1 j x hx t ht
    exact ⟨hA.1,hB.1,hA.2,hB.2⟩
  · intro t ht hne
    have hA := h1.2 t ht hne
    have hB := hL.2 t ht hne
    exact ⟨hA,hB,(hA.const_mul lambda).sub hB⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem compactPotential_finite_box_joint_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hBoxContact : ∀ j : Fin N, ∀ e : PParabolic.CapacityDatum n,
      e.radius = d.radius → e.bottom = d.bottom → e.top = d.top → e.height = d.height →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ×ˢ Icc (s j) (T j) →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))),
        ∀ t ∈ Ioc (s j) (T j), (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo ((T j)-δ) ((T j)+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc ((x0 j) i) ((x0 j) i+(r j))) ×ˢ
        Set.singleton (T j))) = 0) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∀ z ∈ PParabolic.Capacity.continuation d, (∀ j, z.2 ≠ s j) → ContinuousAt P z := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsource := compactPotential_finite_box_slice_continuous hn p hp d N x0 r s T hr hst hK hBoxContact
  dsimp only at hsource
  have hΩ : IsOpen (PParabolic.Capacity.continuation d) :=
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hOpen : IsOpen (PParabolic.Capacity.continuation d \ d.compactSet) := hΩ.sdiff d.isCompact.isClosed
  have hOff : ContinuousOn P (PParabolic.Capacity.continuation d \ d.compactSet) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.2.1.1
  intro z hz hne
  by_cases hzK : z ∈ d.compactSet
  · have hzK' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      simpa only [← hK] using hzK
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzK'
    have htj : z.2 ∈ Ioc (s j) (T j) :=
      ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hne j)),hj.2.2⟩
    exact (hsource.1 j z.1 hj.1 z.2 htj).2
  · have hz' : z ∈ PParabolic.Capacity.continuation d \ d.compactSet := ⟨hz,hzK⟩
    exact (hOff z hz').continuousAt (hOpen.mem_nhds hz')

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem compactPotential_height_actual_zero_trace_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    ∀ T : ℝ, d.bottom < T →
      ∃ wOne wLambda : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp wOne p.q (volume.restrict (Ioo d.bottom T)) ∧
        MemLp wLambda p.q (volume.restrict (Ioo d.bottom T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          (((wOne t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
            fun x => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle dOne) (x,t)).toReal) ∧
          (((wLambda t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
            fun x => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle dLambda) (x,t)).toReal) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  intro T hT
  obtain ⟨wOne,hOne,hOneEq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p (Or.inr hp) dOne T hT
  obtain ⟨wLambda,hLambda,hLambdaEq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p (Or.inr hp) dLambda T hT
  refine ⟨wOne,wLambda,hOne,hLambda,?_⟩
  filter_upwards [hOneEq,hLambdaEq] with t htOne htLambda
  exact ⟨htOne,htLambda⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener
private theorem weighted_zeroTrace_integral_has_spatial_gradient
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {b T : ℝ} (_hbt : b < T) (Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hZ : MemLp Z p.q (volume.restrict (Ioo b T)))
    {τ t : ℝ} (hτ : 0 < τ) :
    ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) • Z s
        ∂volume.restrict (Ioo b T) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (W.val.fst : PParabolic.Space n → ℝ)
        (fun x i => W.val.snd x i) := by
  let k : ℝ → ℝ := fun s => if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0
  have hkmeas : Measurable k := by
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul
        (Real.continuous_exp.comp (continuous_const.sub continuous_id |>.div_const τ)).measurable)
      measurable_const
  let M : ℝ := τ⁻¹ * Real.exp ((t-b)/τ)
  have hM : 0 ≤ M := mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo b T), ‖k s‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hts : t < s
    · have harg : (t-s)/τ ≤ (t-b)/τ := by
        apply (div_le_div_iff_of_pos_right hτ).2
        linarith [hs.1]
      have he : Real.exp ((t-s)/τ) ≤ Real.exp ((t-b)/τ) := Real.exp_le_exp.mpr harg
      simp only [k, if_pos hts, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hτ) (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left he (inv_pos.mpr hτ).le
    · simp [k, hts, hM]
  have hk : MemLp k ∞ (volume.restrict (Ioo b T)) :=
    MemLp.of_bound hkmeas.aestronglyMeasurable M hbound
  have hF : MemLp (fun s => k s • Z s) p.q (volume.restrict (Ioo b T)) := hZ.smul hk
  let W : PParabolic.FunctionSpaces.ZeroTraceClass p hD := ∫ s, k s • Z s ∂volume.restrict (Ioo b T)
  have hW : W = ∫ s, k s • Z s ∂volume.restrict (Ioo b T) := rfl
  refine ⟨W, ?_, ?_⟩
  · simpa only [k] using hW
  · exact PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD W.property

/-- The value and the weak spatial-gradient class of a finite-window forward
average are the corresponding Bochner averages of the source zero-trace
profiles. In particular, the gradient is the coherent weak gradient of the
averaged value, rather than a separately chosen representative. -/
private theorem weighted_zeroTrace_integral_components
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {b T : ℝ} (_hbt : b < T) (Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hZ : MemLp Z p.q (volume.restrict (Ioo b T)))
    {τ t : ℝ} (hτ : 0 < τ) :
    ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) • Z s
        ∂volume.restrict (Ioo b T) ∧
      W.val.fst = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) •
        (Z s).val.fst ∂volume.restrict (Ioo b T) ∧
      W.val.snd = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) •
        (Z s).val.snd ∂volume.restrict (Ioo b T) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (W.val.fst : PParabolic.Space n → ℝ)
        (fun x i => W.val.snd x i) := by
  obtain ⟨W, hW, hweak⟩ :=
    weighted_zeroTrace_integral_has_spatial_gradient p hD _hbt Z hZ (τ := τ) (t := t) hτ
  let k : ℝ → ℝ := fun s => if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0
  have hkmeas : Measurable k := by
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul
        (Real.continuous_exp.comp (continuous_const.sub continuous_id |>.div_const τ)).measurable)
      measurable_const
  let M : ℝ := τ⁻¹ * Real.exp ((t-b)/τ)
  have hM : 0 ≤ M := mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo b T), ‖k s‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hts : t < s
    · have harg : (t-s)/τ ≤ (t-b)/τ := by
        apply (div_le_div_iff_of_pos_right hτ).2
        linarith [hs.1]
      have he : Real.exp ((t-s)/τ) ≤ Real.exp ((t-b)/τ) := Real.exp_le_exp.mpr harg
      simp only [k, if_pos hts, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr hτ) (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left he (inv_pos.mpr hτ).le
    · simp [k, hts, hM]
  have hk : MemLp k ∞ (volume.restrict (Ioo b T)) :=
    MemLp.of_bound hkmeas.aestronglyMeasurable M hbound
  have hF : MemLp (fun s => k s • Z s) p.q (volume.restrict (Ioo b T)) := hZ.smul hk
  let Lval : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let Lgrad : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    (WithLp.sndL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hval (X : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : Lval X = X.val.fst := rfl
  have hgrad (X : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : Lgrad X = X.val.snd := rfl
  have hvalavg : Lval W = ∫ s, k s • (Z s).val.fst
      ∂volume.restrict (Ioo b T) := by
    calc
      Lval W = Lval (∫ s, k s • Z s ∂volume.restrict (Ioo b T)) := by rw [hW]
      _ = ∫ s, Lval (k s • Z s) ∂volume.restrict (Ioo b T) :=
        (Lval.integral_comp_comm (hF.integrable (show 1 ≤ p.q from Fact.out))).symm
      _ = ∫ s, k s • Lval (Z s) ∂volume.restrict (Ioo b T) := by
        apply integral_congr_ae
        filter_upwards with s
        change WithLp.fst ((k s) • (Z s).val) = _
        rw [WithLp.smul_fst]
        exact congrArg (fun v => k s • v) (hval (Z s))
      _ = ∫ s, k s • (Z s).val.fst ∂volume.restrict (Ioo b T) := rfl
  have hgradavg : Lgrad W = ∫ s, k s • (Z s).val.snd
      ∂volume.restrict (Ioo b T) := by
    calc
      Lgrad W = Lgrad (∫ s, k s • Z s ∂volume.restrict (Ioo b T)) := by rw [hW]
      _ = ∫ s, Lgrad (k s • Z s) ∂volume.restrict (Ioo b T) :=
        (Lgrad.integral_comp_comm (hF.integrable (show 1 ≤ p.q from Fact.out))).symm
      _ = ∫ s, k s • Lgrad (Z s) ∂volume.restrict (Ioo b T) := by
        apply integral_congr_ae
        filter_upwards with s
        change WithLp.snd ((k s) • (Z s).val) = _
        rw [WithLp.smul_snd]
        exact congrArg (fun v => k s • v) (hgrad (Z s))
      _ = ∫ s, k s • (Z s).val.snd ∂volume.restrict (Ioo b T) := rfl
  refine ⟨W, ?_, ?_, ?_, hweak⟩
  · simpa only [k] using hW
  · simpa only [hval] using hvalavg
  · simpa only [hgrad] using hgradavg

end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- On each finite continuation window, the compact-potential profiles have
weak spatial gradients. Their forward exponential averages are represented by
zero-trace profiles whose gradients are the Bochner averages of the source
gradient classes. -/
private theorem compactPotential_height_forward_truncated_average_has_weak_gradient
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (T : ℝ) (hT : d.bottom < T) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ wOne wLambda : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
      MemLp wOne p.q (volume.restrict (Ioo d.bottom T)) ∧
      MemLp wLambda p.q (volume.restrict (Ioo d.bottom T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo d.bottom T),
        (((wOne s).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
          fun x => POne (x,s)) ∧
        (((wLambda s).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
          fun x => PLambda (x,s))) ∧
      (∀ᵐ s ∂volume.restrict (Ioo d.bottom T),
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius) (fun x => POne (x,s))
          (fun x i => (wOne s).val.snd x i) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius) (fun x => PLambda (x,s))
          (fun x i => (wLambda s).val.snd x i)) ∧
      ∀ t ∈ Ioo d.bottom T, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        W = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) •
          (lambda • wOne s - wLambda s) ∂volume.restrict (Ioo d.bottom T) ∧
        W.val.fst = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) •
          (lambda • wOne s - wLambda s).val.fst
            ∂volume.restrict (Ioo d.bottom T) ∧
        W.val.snd = ∫ s, (if t < s then τ⁻¹ * Real.exp ((t-s)/τ) else 0) •
          (lambda • wOne s - wLambda s).val.snd
            ∂volume.restrict (Ioo d.bottom T) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius) (W.val.fst : PParabolic.Space n → ℝ)
          (fun x i => W.val.snd x i) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle dLambda) z).toReal
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall d.radius
  obtain ⟨wOne,wLambda,hOne,hLambda,hEq⟩ :=
    compactPotential_height_actual_zero_trace_profiles hn p hp d lambda hlambda T hT
  have hActualGrad : ∀ᵐ s ∂volume.restrict (Ioo d.bottom T),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => POne (x,s))
        (fun x i => (wOne s).val.snd x i) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PLambda (x,s))
        (fun x i => (wLambda s).val.snd x i) := by
    filter_upwards [hEq] with s hs
    have hOne' : PParabolic.FunctionSpaces.HasWeakGradientOn D
        ((wOne s).val.fst : PParabolic.Space n → ℝ)
        (fun x i => (wOne s).val.snd x i) := by
      exact PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD (wOne s).property
    have hLambda' : PParabolic.FunctionSpaces.HasWeakGradientOn D
        ((wLambda s).val.fst : PParabolic.Space n → ℝ)
        (fun x i => (wLambda s).val.snd x i) := by
      exact PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD (wLambda s).property
    have hsOne : ((wOne s).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => POne (x,s) := by simpa [D] using hs.1
    have hsLambda : ((wLambda s).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => PLambda (x,s) := by simpa [D] using hs.2
    exact ⟨(PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hOne') hsOne (fun i => EventuallyEq.rfl)),
      (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hLambda') hsLambda (fun i => EventuallyEq.rfl))⟩
  refine ⟨wOne,wLambda,hOne,hLambda,hEq,hActualGrad,?_⟩
  intro t _ht
  let Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun s => lambda • wOne s - wLambda s
  have hZ : MemLp Z p.q (volume.restrict (Ioo d.bottom T)) := by
    change MemLp (fun s => lambda • wOne s - wLambda s) p.q
      (volume.restrict (Ioo d.bottom T))
    exact (hOne.const_smul lambda).sub hLambda
  obtain ⟨W,hW,hscalar,hgradient,hweak⟩ :=
    weighted_zeroTrace_integral_components p hD hT Z hZ (τ := τ) (t := t) hτ
  refine ⟨W, ?_, ?_, ?_, hweak⟩
  · simpa only [Z] using hW
  · exact hscalar
  · exact hgradient

end Wiener.Necessity
end
