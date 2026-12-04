/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
public import PParabolic.Elliptic.LocalEnergy.Degenerate.OriginalTailDecay
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialForwardContinuity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The algebraic dissipation identity for the actual height-potential
forward average, on almost every source time section. -/
private theorem compact_potential_forward_time_dissipation_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => v (x,t)) ((v (x,t)-q (x,t))/τ) t ∧
        q (x,t) * deriv (fun t => v (x,t)) t =
          v (x,t) * deriv (fun t => v (x,t)) t - τ⁻¹ * (q (x,t)-v (x,t))^2 ∧
        0 ≤ τ⁻¹ * (q (x,t)-v (x,t))^2 := by
  dsimp only
  have hder := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_forward_exponential_derivatives
    hn p hp d lambda hlambda hτ
  dsimp only at hder
  filter_upwards [hder] with x hx
  filter_upwards [hx] with t ht
  refine ⟨ht.1, ?_, mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)⟩
  rw [ht.1.deriv]
  have hne : τ ≠ 0 := ne_of_gt hτ
  field_simp
  ring

end Wiener.Necessity

namespace Wiener.Necessity

/-- The dissipation identity integrated over an arbitrary finite source slab. -/
private theorem compact_potential_forward_time_dissipation_finite_slab
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a c : ℝ) (ha : d.bottom < a) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => (v z-q z)/τ
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    Integrable (fun z => q z * D z) (volume.restrict Q) ∧
    Integrable (fun z => v z * D z) (volume.restrict Q) ∧
    Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) ∧
    (∫ z in Q, q z * D z) =
      (∫ z in Q, v z * D z) - (∫ z in Q, τ⁻¹ * (q z-v z)^2) ∧
    (∫ z in Q, q z * D z) ≤ (∫ z in Q, v z * D z) := by
  dsimp only
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle {d with height := 1, height_pos := by norm_num}) z).toReal -
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle {d with height := lambda, height_pos := hlambda.1}) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let D : PParabolic.Space n × ℝ → ℝ := fun z => (v z-q z)/τ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  change Integrable (fun z => q z * D z) (volume.restrict Q) ∧
    Integrable (fun z => v z * D z) (volume.restrict Q) ∧
    Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) ∧
    (∫ z in Q, q z * D z) = (∫ z in Q, v z * D z) -
      (∫ z in Q, τ⁻¹ * (q z-v z)^2) ∧
    (∫ z in Q, q z * D z) ≤ (∫ z in Q, v z * D z)
  have h := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ a c ha
  change MemLp q 2 (volume.restrict Q) ∧ _ ∧ MemLp v 2 (volume.restrict Q) ∧
    MemLp D 2 (volume.restrict Q) ∧ _ at h
  have hiq := h.1.integrable_mul h.2.2.2.1
  have hiv := h.2.2.1.integrable_mul h.2.2.2.1
  change Integrable (fun z => q z * D z) (volume.restrict Q) at hiq
  change Integrable (fun z => v z * D z) (volume.restrict Q) at hiv
  have hd := h.1.sub h.2.2.1
  have hisq : Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) := by
    convert (hd.integrable_mul hd).const_mul τ⁻¹ using 1; ext z; simp [sq]
  have he : (∫ z in Q, q z * D z) = (∫ z in Q, v z * D z) -
      (∫ z in Q, τ⁻¹ * (q z-v z)^2) := by
    rw [← integral_sub hiv hisq]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [D]
    have ht : τ ≠ 0 := ne_of_gt hτ
    field_simp
    ring
  have hnneg : 0 ≤ ∫ z in Q, τ⁻¹ * (q z-v z)^2 :=
    integral_nonneg (fun z => mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))
  exact ⟨hiq,hiv,hisq,he,by linarith⟩

end Wiener.Necessity

namespace Wiener.Necessity

/-- A forward exponential average has the quadratic endpoint identity on
any finite interval where the weighted future integral is defined. -/
private theorem forward_exponential_quadratic_endpoint
    {f : ℝ → ℝ} {τ b a c : ℝ} (hτ : 0 < τ) (hba : b < a) (hac : a < c)
    (hf : IntegrableOn (fun s => f s * Real.exp (-s/τ)) (Ioi b)) :
    let v : ℝ → ℝ := fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)
    (∫ t in Ioo a c, v t * ((v t-f t)/τ)) = (v c ^ 2 - v a ^ 2) / 2 := by
  dsimp only
  let v : ℝ → ℝ := fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)
  change (∫ t in Ioo a c, v t * ((v t-f t)/τ)) = (v c ^ 2 - v a ^ 2) / 2
  have hv : AbsolutelyContinuousOnInterval v a c :=
    PParabolic.Capacity.Internal.Necessity.forward_exponential_absolutelyContinuousOnInterval hτ hba hac hf
  have hh := hv.integral_mul_deriv_eq_deriv_mul hv
  rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo] at hh
  have hder := (PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt hτ hf).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (show Ioo a c ⊆ Ioi b from
      fun _ ht => hba.trans ht.1)))
  have heq : (∫ t in Ioo a c, v t * deriv v t) =
      ∫ t in Ioo a c, v t * ((v t-f t)/τ) := by
    apply integral_congr_ae
    filter_upwards [hder] with t ht
    rw [ht.deriv]
  have heq' : (∫ t in Ioo a c, deriv v t * v t) =
      ∫ t in Ioo a c, v t * ((v t-f t)/τ) := by
    rw [← heq]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  rw [heq, heq'] at hh
  nlinarith [hh]

end Wiener.Necessity

namespace Wiener.Necessity

/-- The finite-slab quadratic endpoint formula holds for almost every
spatial slice of the actual height-difference potential. -/
private theorem compact_potential_forward_quadratic_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a c : ℝ) (ha : d.bottom < a) (hac : a < c) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      (∫ t in Ioo a c, v (x,t) * ((v (x,t)-q (x,t))/τ)) =
        (v (x,c)^2-v (x,a)^2)/2 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  change ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
    (∫ t in Ioo a c, v (x,t) * ((v (x,t)-q (x,t))/τ)) =
      (v (x,c)^2-v (x,a)^2)/2
  have h1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have h2 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact h1.2.1.1.1
  have hm2 : AEStronglyMeasurable PLambda ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
      (volume.restrict (Ioi d.bottom))) := by
    rw [Measure.prod_restrict]
    exact h2.2.1.1.1
  have hbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
  change ∀ z ∈ PParabolic.Capacity.continuation d, |q z| ≤ lambda at hbound
  filter_upwards [hm1.prodMk_left, hm2.prodMk_left,
    ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx1 hx2 hxball
  have hmeas : AEStronglyMeasurable (fun s => q (x,s))
      (volume.restrict (Ioi d.bottom)) := (hx1.const_mul lambda).sub hx2
  have hw := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hmeas
    (fun s hs => hbound (x,s) ⟨hxball,hs⟩)
  exact forward_exponential_quadratic_endpoint hτ ha hac hw

end Wiener.Necessity

namespace Wiener.Necessity

/-- The space-time integral of the quadratic term is the spatial integral of
the two endpoint squares on every finite source slab. -/
private theorem compact_potential_forward_spacetime_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a c : ℝ) (ha : d.bottom < a) (hac : a < c) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
      ∫ x in PParabolic.euclideanBall d.radius, (v (x,c)^2-v (x,a)^2)/2 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  change (∫ z in Q, v z * ((v z-q z)/τ)) =
      ∫ x in B, (v (x,c)^2-v (x,a)^2)/2
  have hslab := compact_potential_forward_time_dissipation_finite_slab
    hn p hp d lambda hlambda hτ a c ha
  have hint : Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict Q) := hslab.2.1
  have hsections := compact_potential_forward_quadratic_endpoint hn p hp d lambda hlambda hτ a c ha hac
  change ∀ᵐ x ∂volume.restrict B,
    (∫ t in Ioo a c, v (x,t) * ((v (x,t)-q (x,t))/τ)) =
      (v (x,c)^2-v (x,a)^2)/2 at hsections
  have hm : volume.restrict Q = (volume.restrict B).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hm] at hint ⊢
  rw [integral_prod _ hint]
  exact integral_congr_ae hsections

end Wiener.Necessity

namespace Wiener.Necessity

/-- Exact finite-slab time contribution with its spatial endpoint term and
nonnegative dissipation, for the literal compact-potential height difference. -/
private theorem compact_potential_forward_slab_endpoint_dissipation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a c : ℝ) (ha : d.bottom < a) (hac : a < c) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => (v z-q z)/τ
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    Integrable (fun z => q z * D z) (volume.restrict Q) ∧
    Integrable (fun z => v z * D z) (volume.restrict Q) ∧
    Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) ∧
    (∫ z in Q, q z * D z) =
      (∫ z in Q, v z * D z) - (∫ z in Q, τ⁻¹ * (q z-v z)^2) ∧
    (∫ z in Q, v z * D z) =
      (∫ x in PParabolic.euclideanBall d.radius, (v (x,c)^2-v (x,a)^2)/2) ∧
    0 ≤ ∫ z in Q, τ⁻¹ * (q z-v z)^2 := by
  dsimp only
  have h := compact_potential_forward_time_dissipation_finite_slab hn p hp d lambda hlambda hτ a c ha
  have he := compact_potential_forward_spacetime_endpoint hn p hp d lambda hlambda hτ a c ha hac
  dsimp only at h he
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,he,?_⟩
  exact integral_nonneg (fun z => mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))

end Wiener.Necessity

namespace Wiener.Necessity

/-- A measurable tail tending to zero retains that decay after forward
exponential averaging. -/
private theorem forward_exponential_average_tendsto_zero
    {f : ℝ → ℝ} {τ b : ℝ} (hτ : 0 < τ)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t => τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t-s)/τ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf (ε/2) (by positivity)
  let T' := max b T
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi T')) :=
    hfm.mono_measure (Measure.restrict_mono_set volume (by
      intro s hs
      change max b T < s at hs
      exact lt_of_le_of_lt (le_max_left _ _) hs))
  have hbound : ∀ s ∈ Ioi T', |f s| ≤ ε/2 := by
    intro s hs
    have hsT : T ≤ s := le_trans (le_max_right _ _) (le_of_lt hs)
    have h := hT s hsT
    simpa only [Real.dist_eq, sub_zero] using h.le
  refine ⟨T'+1, ?_⟩
  intro t ht
  have htt : T' < t := by linarith
  have hh := PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ hmeas hbound htt
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hh (by linarith)

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
/-- The actual canonical compact potential is continuous and bounded on
the tail after the containing source cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ContinuousOn P (PParabolic.euclideanBall d.radius ×ˢ Ioi d.top) ∧
    ∀ z ∈ PParabolic.euclideanBall d.radius ×ˢ Ioi d.top, 0 ≤ P z ∧ P z ≤ d.height := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  change ContinuousOn P (PParabolic.euclideanBall d.radius ×ˢ Ioi d.top) ∧
    ∀ z ∈ PParabolic.euclideanBall d.radius ×ˢ Ioi d.top, 0 ≤ P z ∧ P z ≤ d.height
  have hsub : PParabolic.euclideanBall d.radius ×ˢ Ioi d.top ⊆ PParabolic.Capacity.continuation d \ d.compactSet := by
    intro z hz
    refine ⟨⟨hz.1,d.bottom_lt_top.trans hz.2⟩,?_⟩
    intro hzK
    have hK := d.subset hzK
    have hzt : d.top < z.2 := hz.2
    have hKtop : z.2 < d.top := hK.2.2
    exact (not_lt_of_ge hzt.le) hKtop
  have hpar := PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set hn p (Or.inr hp) d
  have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1
  refine ⟨hpar.1.mono hsub,?_⟩
  intro z hz
  exact hb z (hsub hz).1

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Degenerate Wiener.LocalEnergy.Weak

/-- The actual compact potential supplies the zero-lateral homogeneous tail
data for the torsion-decay estimate. -/
private theorem compact_potential_original_tail_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p d.radius d.top d.height
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let U : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioi d.top
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d \ d.compactSet
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hUV : U ⊆ V := by
    intro z hz
    refine ⟨⟨hz.1,d.bottom_lt_top.trans hz.2⟩,?_⟩
    intro hzK
    have hK := d.subset hzK
    have hzt : d.top < z.2 := hz.2
    exact (not_lt_of_ge hzt.le) hK.2.2
  have hUopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hweak := (PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set hn p (Or.inr hp) d).2
  change PParabolic.IsWeakSolution p V P at hweak
  obtain ⟨J,hJ,heqJ⟩ := hweak.2
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U P := by
    refine ⟨hweak.1.1.mono_measure (Measure.restrict_mono hUV le_rfl),?_⟩
    intro D hD b c hbc hc hs
    exact hweak.1.2 D hD b c hbc hc (hs.trans hUV)
  have hcohJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J := by
    refine ⟨hJ.1.mono_measure (Measure.restrict_mono hUV le_rfl),?_⟩
    intro D hD b c hbc hc hs
    exact hJ.2 D hD b c hbc hc (hs.trans hUV)
  have heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ y) = 0 := by
    intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule V := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hUV⟩
    have hzeroU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P J φ.val (fun hs => hz (φ.property.2.2 hs))
    have hzeroV (z : PParabolic.Space n × ℝ) (hz : z ∉ V) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P J φ.val (fun hs => hz (hUV (φ.property.2.2 hs)))
    calc
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ y) = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU
      _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J ψ y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
      _ = 0 := heqJ ψ
  obtain ⟨H,hraw,_henergy,hprofiles⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p (Or.inr hp) d
  change PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H at hraw
  have hUcont : U ⊆ PParabolic.Capacity.continuation d := fun z hz => (hUV hz).1
  have hcohH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P H := by
    have hh := hraw.1.hasCoherentSpatialGradient
    refine ⟨hh.1.mono_measure (Measure.restrict_mono hUcont le_rfl),?_⟩
    intro D hD b c hbc hc hs
    exact hh.2 D hD b c hbc hc (hs.trans hUcont)
  obtain ⟨_G,_hm,_hE,_hw,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hUopen P hlocal
  have hHJ : H =ᵐ[volume.restrict U] J := (huniq H hcohH.1 hcohH.2).1.symm.trans (huniq J hcohJ.1 hcohJ.2).1
  have hbound : ∀ᵐ z ∂volume.restrict U, 0 ≤ P z ∧ P z ≤ d.height := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).2 z hz
  refine ⟨J,hlocal,hcohJ,heq,hbound,?_⟩
  intro b hb T hbT
  have hb0 : d.bottom < b := d.bottom_lt_top.trans hb
  have hT0 : d.bottom < T := hb0.trans hbT
  obtain ⟨w,hw,hval,hgrad,hE⟩ := hprofiles T hT0
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p)
    (ho := PParabolic.Analysis.isOpen_euclideanBall d.radius) (hb := PParabolic.Analysis.isBounded_euclideanBall d.radius)
  let z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
      (PParabolic.Analysis.isBounded_euclideanBall d.radius) := fun t => E.symm (w t)
  have hsub : Ioo b T ⊆ Ioo d.bottom T := fun _ ht => ⟨hb0.trans ht.1,ht.2⟩
  have hw' := hw.mono_measure (Measure.restrict_mono_set volume hsub)
  have hz : MemLp z p.q (volume.restrict (Ioo b T)) := E.symm.toContinuousLinearMap.comp_memLp' hw'
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] (fun x => P (x,t)) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] (fun x => H (x,t)) := by
    filter_upwards [hval.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)),
      hgrad.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with t ht1 ht2
    simpa only [z,E,PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp,PParabolic.FunctionSpaces.DirichletSpace.gradientLp,PParabolic.FunctionSpaces.DirichletSpace.fromClass] using And.intro ht1 ht2
  have hHJ' : H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T] J := by
    have hsubset : B ×ˢ Ioo b T ⊆ U := fun _ ht => ⟨ht.1,hb.trans ht.2.1⟩
    have hh := hHJ.filter_mono (ae_mono (Measure.restrict_mono_set volume hsubset))
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  have hsectionsHJ := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hHJ'
  refine ⟨z,hz,?_,?_⟩
  · filter_upwards [hsec,hsectionsHJ] with t ht hq
    exact ⟨ht.1,ht.2.trans hq⟩
  · exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (subset_refl B) hsub))) EventuallyEq.rfl hHJ')

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.LocalEnergy.Degenerate

/-- The torsion-barrier decay applies to the actual compact potential,
with its continuous representative identified on the whole source tail. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ContinuousOn P (PParabolic.euclideanBall d.radius ×ˢ Ioi d.top) ∧
    Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => P (x,t)) '' PParabolic.euclideanBall d.radius))
      atTop (𝓝 0) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  change ContinuousOn P (PParabolic.euclideanBall d.radius ×ˢ Ioi d.top) ∧
    Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => P (x,t)) '' PParabolic.euclideanBall d.radius))
      atTop (𝓝 0)
  have hc := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).1
  obtain ⟨V,hVc,hVae,hVlim⟩ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.full_tail_decay hn p (Or.inl hp)
    d.radius d.top d.height d.radius_pos P (Wiener.Necessity.compact_potential_original_tail_data hn p hp d)
  have hpoint := Measure.eqOn_open_of_ae_eq hVae
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) hVc hc
  refine ⟨hc,?_⟩
  apply hVlim.congr'
  filter_upwards [eventually_gt_atTop d.top] with t ht
  apply congrArg sSup
  apply Set.image_congr
  intro x hx
  exact hpoint ⟨hx,ht⟩

end Wiener.Necessity



namespace Wiener.Necessity

/-- Every spatial section of the actual compact potential decays along the
tail, as a consequence of the uniform torsion bound. -/
private theorem compact_potential_tail_section_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) :
    Tendsto (fun t : ℝ =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)
      atTop (𝓝 0) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let S : ℝ → ℝ := fun t => sSup ((fun x : PParabolic.Space n => P (x,t)) '' PParabolic.euclideanBall d.radius)
  have hS : Tendsto S atTop (𝓝 0) := (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp d).2
  have hbound := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).2
  change Tendsto (fun t => P (x,t)) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp hS ε hε
  refine ⟨max T d.top + 1,?_⟩
  intro t ht
  have htT : T ≤ t := by linarith [le_max_left T d.top]
  have httop : d.top < t := by linarith [le_max_right T d.top]
  have hsmall := hT t htT
  have hpt := hbound (x,t) ⟨hx,httop⟩
  have hbdd : BddAbove ((fun x : PParabolic.Space n => P (x,t)) '' PParabolic.euclideanBall d.radius) := by
    refine ⟨d.height,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hbound (y,t) ⟨hy,httop⟩).2
  have hpS : P (x,t) ≤ S t := le_csSup hbdd ⟨x,hx,rfl⟩
  have hSlt : S t < ε := by
    have := (abs_lt.mp (by simpa only [Real.dist_eq,sub_zero] using hsmall)).2
    exact this
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hpt.1]
  exact lt_of_le_of_lt hpS hSlt

end Wiener.Necessity

namespace Wiener.Necessity

/-- The forward regularization of the actual height difference decays on
every spatial section of the source ball. -/
private theorem compact_potential_height_forward_section_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : ℝ → ℝ := fun s =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) (x,s)).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) (x,s)).toReal
    Tendsto (fun t => τ⁻¹ * ∫ s in Ioi t, q s * Real.exp ((t-s)/τ)) atTop (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : ℝ → ℝ := fun s =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) (x,s)).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) (x,s)).toReal
  change Tendsto (fun t => τ⁻¹ * ∫ s in Ioi t, q s * Real.exp ((t-s)/τ)) atTop (𝓝 0)
  have h1 := compact_potential_tail_section_tendsto_zero hn p hp dOne x hx
  have h2 := compact_potential_tail_section_tendsto_zero hn p hp dLambda x hx
  have hq : Tendsto q atTop (𝓝 0) := by
    have h := (h1.const_mul lambda).sub h2
    simpa only [q,mul_zero,sub_zero,dOne,dLambda] using h
  have hm := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda x hx).1
  change AEStronglyMeasurable q (volume.restrict (Ioi d.bottom)) at hm
  exact forward_exponential_average_tendsto_zero hτ hm hq

end Wiener.Necessity

namespace Wiener.Necessity

/-- The terminal spatial quadratic endpoint of the actual finite-box height
forward average tends to zero. -/
private theorem compact_potential_height_forward_terminal_square_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    Tendsto (fun t => ∫ x in PParabolic.euclideanBall d.radius, (v (x,t))^2) atTop (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  change Tendsto (fun t => ∫ x in B, (v (x,t))^2) atTop (𝓝 0)
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) d.radius).measure_lt_top.ne
  have hc := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hst hK (fun _ => 1) continuous_const).1
  change ContinuousOn v (PParabolic.Capacity.continuation d) at hc
  have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  change ∀ x ∈ B, AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
    ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda at hs
  have hm : ∀ᶠ t in atTop, AEStronglyMeasurable (fun x => (v (x,t))^2) (volume.restrict B) := by
    filter_upwards [eventually_gt_atTop d.bottom] with t ht
    have hct : ContinuousOn (fun x => v (x,t)) B := by
      apply hc.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx,ht⟩
    exact (hct.pow 2).aestronglyMeasurable hB
  have hb : ∀ᶠ t in atTop, ∀ᵐ x ∂volume.restrict B, ‖(v (x,t))^2‖ ≤ lambda^2 := by
    filter_upwards [eventually_gt_atTop d.bottom] with t ht
    filter_upwards [ae_restrict_mem hB] with x hx
    have hv : |v (x,t)| ≤ lambda :=
      PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ (hs x hx).1 (hs x hx).2 ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (v (x,t)), sq_abs (v (x,t))]
  have hlim : ∀ᵐ x ∂volume.restrict B, Tendsto (fun t => (v (x,t))^2) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hB] with x hx
    have h := compact_potential_height_forward_section_tendsto_zero hn p hp d lambda hlambda hτ x hx
    change Tendsto (fun t => v (x,t)) atTop (𝓝 0) at h
    simpa using h.pow 2
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ : PParabolic.Space n => lambda^2)
    hm hb (integrable_const _) hlim
  simpa only [integral_zero] using h

end Wiener.Necessity

namespace Wiener.Necessity

/-- On expanding finite slabs, the quadratic time term converges to the
negative initial endpoint energy for the actual compact-potential average. -/
private theorem compact_potential_forward_quadratic_global_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (ha : d.bottom < a)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    Tendsto (fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) atTop
      (𝓝 (-(∫ x in B, (v (x,a))^2)/2)) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  change Tendsto (fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) atTop
      (𝓝 (-(∫ x in B, (v (x,a))^2)/2))
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) d.radius).measure_lt_top.ne
  have hc := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hst hK (fun _ => 1) continuous_const).1
  change ContinuousOn v (PParabolic.Capacity.continuation d) at hc
  have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  change ∀ x ∈ B, AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
    ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda at hs
  have hI (t : ℝ) (ht : d.bottom < t) : Integrable (fun x => (v (x,t))^2) (volume.restrict B) := by
    have hct : ContinuousOn (fun x => v (x,t)) B := by
      apply hc.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx,ht⟩
    apply Integrable.of_bound ((hct.pow 2).aestronglyMeasurable hB) (lambda^2)
    filter_upwards [ae_restrict_mem hB] with x hx
    have hv : |v (x,t)| ≤ lambda :=
      PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ (hs x hx).1 (hs x hx).2 ht
    change ‖(v (x,t))^2‖ ≤ lambda^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (v (x,t)),sq_abs (v (x,t))]
  have htail := compact_potential_height_forward_terminal_square_tendsto_zero hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK
  change Tendsto (fun t => ∫ x in B, (v (x,t))^2) atTop (𝓝 0) at htail
  have hlim := (htail.sub_const (∫ x in B, (v (x,a))^2)).div_const 2
  have hlim' : Tendsto (fun c => ((∫ x in B, (v (x,c))^2) -
      (∫ x in B, (v (x,a))^2))/2) atTop
      (𝓝 (-(∫ x in B, (v (x,a))^2)/2)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop a] with c hac
  have he := compact_potential_forward_spacetime_endpoint hn p hp d lambda hlambda hτ a c ha hac
  change (∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
    ∫ x in B, ((v (x,c))^2-(v (x,a))^2)/2 at he
  have hcb : d.bottom < c := ha.trans hac
  rw [he, integral_div, integral_sub (hI c hcb) (hI a ha)]

end Wiener.Necessity

namespace Wiener.Necessity

private theorem compact_potential_forward_quadratic_global_nonpositive
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (ha : d.bottom < a)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    Tendsto (fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) atTop
      (𝓝 (-(∫ x in B, (v (x,a))^2)/2)) ∧
    -(∫ x in B, (v (x,a))^2)/2 ≤ 0 := by
  dsimp only
  refine ⟨compact_potential_forward_quadratic_global_limit hn p hp d lambda hlambda hτ a ha
    N x0 r s T hr hst hK, ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  exact neg_nonpos.mpr (integral_nonneg (fun _ => sq_nonneg _))

end Wiener.Necessity

namespace Wiener.Necessity

private theorem compact_potential_forward_time_asymptotically_nonpositive
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (ha : d.bottom < a)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop,
      (∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ)) ≤ ε := by
  dsimp only
  intro ε hε
  have hQ := compact_potential_forward_quadratic_global_nonpositive hn p hp d lambda hlambda hτ a ha
    N x0 r s T hr hst hK
  have hevent := hQ.1.eventually (Iio_mem_nhds (lt_of_le_of_lt hQ.2 hε))
  filter_upwards [hevent,eventually_gt_atTop a] with c hc hac
  have h := compact_potential_forward_time_dissipation_finite_slab hn p hp d lambda hlambda hτ a c ha
  exact le_trans h.2.2.2.2 (le_of_lt hc)

end Wiener.Necessity

namespace Wiener.Necessity

/-- The source time identity in extended improper-integral form: every
finite slab has the displayed identity, the quadratic term converges to its
initial endpoint, and the nonnegative dissipation has a monotone extended
limit. The conclusion allows the improper integral to be minus infinity. -/
private theorem compact_potential_forward_time_improper_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (ha : d.bottom < a)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ)
    let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
    let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
    let A : ℝ := -(∫ x in B, (v (x,a))^2)/2
    let D : EReal := ⨆ c : ℝ, (S c : EReal)
    (∀ c : ℝ, J c = H c - S c) ∧
    Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧
    Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
    Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal) - D)) ∧
    (A : EReal) - D ≤ 0 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ)
  let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
  let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
  let A : ℝ := -(∫ x in B, (v (x,a))^2)/2
  let D : EReal := ⨆ c : ℝ, (S c : EReal)
  change (∀ c : ℝ, J c = H c - S c) ∧ Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧
    Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
    Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal) - D)) ∧
    (A : EReal) - D ≤ 0
  have heq (c : ℝ) : J c = H c - S c := by
    have h := compact_potential_forward_time_dissipation_finite_slab hn p hp d lambda hlambda hτ a c ha
    exact h.2.2.2.1
  have hquad := compact_potential_forward_quadratic_global_nonpositive hn p hp d lambda hlambda hτ a ha
    N x0 r s T hr hst hK
  change Tendsto H atTop (𝓝 A) ∧ A ≤ 0 at hquad
  have hmono : Monotone S := by
    intro c₁ c₂ hcc
    have hi := (compact_potential_forward_time_dissipation_finite_slab hn p hp d lambda hlambda hτ a c₂ ha).2.2.1
    change Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict (B ×ˢ Ioo a c₂)) at hi
    apply setIntegral_mono_set hi
    · exact Filter.Eventually.of_forall (fun z => mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))
    · exact Filter.Eventually.of_forall (fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 hcc⟩)
  have hmonoE : Monotone (fun c => (S c : EReal)) := fun _ _ h => EReal.coe_le_coe_iff.mpr (hmono h)
  have hD : Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) := tendsto_atTop_iSup hmonoE
  have hDnonneg : 0 ≤ D := by
    apply le_iSup_of_le a
    exact EReal.coe_nonneg.mpr (integral_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)))
  have hAe : Tendsto (fun c => (H c : EReal)) atTop (𝓝 (A : EReal)) := EReal.tendsto_coe.mpr hquad.1
  have hneg := hD.neg
  have hadd : ContinuousAt (fun z : EReal × EReal => z.1 + z.2) ((A : EReal),-D) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hpairs : Tendsto (fun c : ℝ => ((H c : EReal), -(S c : EReal))) atTop
      (𝓝 ((A : EReal), -D)) := hAe.prodMk_nhds hneg
  have hsum : Tendsto (fun c => (H c : EReal) + -(S c : EReal)) atTop (𝓝 ((A : EReal) + -D)) :=
    hadd.tendsto.comp hpairs
  have hJ : Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal) - D)) := by
    apply hsum.congr'
    filter_upwards [] with c
    rw [heq c,EReal.coe_sub]
    rfl
  refine ⟨heq,hquad.1,hquad.2,hmono,hD,hJ,?_⟩
  exact EReal.sub_nonpos.mpr (le_trans (EReal.coe_nonpos.mpr hquad.2) hDnonneg)

end Wiener.Necessity

namespace Wiener.Necessity

/-- Extended improper time-contribution identity on the whole source
cylinder. The initial zero strip cancels the equal quadratic and dissipation
contributions there, so a common interior cutoff represents the integral
from the original bottom. -/
private theorem compact_potential_forward_whole_time_improper_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    ∃ a : ℝ, d.bottom < a ∧
      (∀ z ∈ B ×ˢ Ioo d.bottom a, q z = 0 ∧
        v z * ((v z-q z)/τ) = τ⁻¹ * (q z-v z)^2) ∧
      let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
      let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
      let A : ℝ := -(∫ x in B, (v (x,a))^2)/2
      let D : EReal := ⨆ c : ℝ, (S c : EReal)
      (∀ c > a, (∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)) = H c-S c) ∧
      Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => ((∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ) : ℝ) : EReal))
        atTop (𝓝 ((A : EReal)-D)) ∧ (A : EReal)-D ≤ 0 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  obtain ⟨e₁,he₁,hzero₁⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dOne).2.2.2.2.1
  obtain ⟨e₂,he₂,hzero₂⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dLambda).2.2.2.2.1
  let e := min e₁ e₂
  have he : 0 < e := lt_min he₁ he₂
  let a := d.bottom + e/2
  have ha : d.bottom < a := by dsimp [a]; linarith
  have ha₁ : a < d.bottom+e₁ := by dsimp [a,e]; have h := min_le_left e₁ e₂; linarith
  have ha₂ : a < d.bottom+e₂ := by dsimp [a,e]; have h := min_le_right e₁ e₂; linarith
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∈ B ×ˢ Ioo d.bottom a) : q z = 0 := by
    have h1 := hzero₁ z.1 hz.1 z.2 ⟨hz.2.1,lt_trans hz.2.2 ha₁⟩
    have h2 := hzero₂ z.1 hz.1 z.2 ⟨hz.2.1,lt_trans hz.2.2 ha₂⟩
    change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal = 0 at h1
    change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal = 0 at h2
    change lambda * _ - _ = 0
    rw [h1,h2]
    ring
  let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
  let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
  let A : ℝ := -(∫ x in B, (v (x,a))^2)/2
  let D : EReal := ⨆ c : ℝ, (S c : EReal)
  have himp := compact_potential_forward_time_improper_identity hn p hp d lambda hlambda hτ a ha
    N x0 r s T hr hst hK
  change (∀ c : ℝ, (∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ)) = H c-S c) ∧
    Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧ Monotone S ∧
    Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
    Tendsto (fun c => ((∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ) : ℝ) : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
    (A : EReal)-D ≤ 0 at himp
  have hwhole (c : ℝ) (hac : a < c) :
      (∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)) =
        ∫ z in B ×ˢ Ioo a c, q z * ((v z-q z)/τ) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo).measurableSet.nullMeasurableSet)
    · intro z hz
      exact ⟨hz.1,ha.trans hz.2.1,hz.2.2⟩
    · filter_upwards [] with z hz
      have hzB := hz.1.1
      have hzt := hz.1.2
      have hle : z.2 ≤ a := by
        by_contra hnot
        exact hz.2 ⟨hzB,lt_of_not_ge hnot,hzt.2⟩
      by_cases hlt : z.2 < a
      · rw [hzero z ⟨hzB,hzt.1,hlt⟩,zero_mul]
      · have hza : z.2 = a := le_antisymm hle (le_of_not_gt hlt)
        have hz1 := hzero₁ z.1 hzB z.2 ⟨hzt.1,by rw [hza]; exact ha₁⟩
        have hz2 := hzero₂ z.1 hzB z.2 ⟨hzt.1,by rw [hza]; exact ha₂⟩
        change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal = 0 at hz1
        change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal = 0 at hz2
        have hq : q z = 0 := by dsimp [q]; rw [hz1,hz2]; ring
        rw [hq,zero_mul]
  refine ⟨a,ha,?_,?_⟩
  · intro z hz
    have hzq := hzero z hz
    refine ⟨hzq,?_⟩
    change v z * ((v z-q z)/τ) = τ⁻¹ * (q z-v z)^2
    rw [hzq]
    have ht : τ ≠ 0 := ne_of_gt hτ
    field_simp
    ring
  · change (∀ c > a, (∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)) = H c-S c) ∧
      Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧ Monotone S ∧
      Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => ((∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ) : ℝ) : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      (A : EReal)-D ≤ 0
    refine ⟨fun c hc => (hwhole c hc).trans (himp.1 c),himp.2.1,himp.2.2.1,
      himp.2.2.2.1,himp.2.2.2.2.1,?_,himp.2.2.2.2.2.2⟩
    apply himp.2.2.2.2.2.1.congr'
    filter_upwards [eventually_gt_atTop a] with c hc
    rw [hwhole c hc]

end Wiener.Necessity

namespace Wiener.Necessity

/-- The literal displayed identity holds on every finite slab starting at
the original source bottom, and all three integrands are integrable there. -/
private theorem compact_potential_forward_bottom_slab_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (c : ℝ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom c
    Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict Q) ∧
    Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict Q) ∧
    Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) ∧
    (∫ z in Q, q z * ((v z-q z)/τ)) =
      (∫ z in Q, v z * ((v z-q z)/τ)) - (∫ z in Q, τ⁻¹ * (q z-v z)^2) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo d.bottom c
  change Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict Q) ∧
    Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict Q) ∧
    Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) ∧
    (∫ z in Q, q z * ((v z-q z)/τ)) =
      (∫ z in Q, v z * ((v z-q z)/τ)) - (∫ z in Q, τ⁻¹ * (q z-v z)^2)
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo
  have hQsub : Q ⊆ PParabolic.Capacity.continuation d := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQbounded : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have h1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have h2 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hm1 : AEStronglyMeasurable POne (volume.restrict Q) :=
    h1.2.1.1.1.mono_measure (Measure.restrict_mono_set volume hQsub)
  have hm2 : AEStronglyMeasurable PLambda (volume.restrict Q) :=
    h2.2.1.1.1.mono_measure (Measure.restrict_mono_set volume hQsub)
  have hqm : AEStronglyMeasurable q (volume.restrict Q) := (hm1.const_mul lambda).sub hm2
  have hvcont := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hst hK (fun _ => 1) continuous_const).1
  change ContinuousOn v (PParabolic.Capacity.continuation d) at hvcont
  have hvm : AEStronglyMeasurable v (volume.restrict Q) := (hvcont.mono hQsub).aestronglyMeasurable hQ
  have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  change ∀ x ∈ B, AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
    ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda at hs
  have hq : MemLp q 2 (volume.restrict Q) := by
    apply MemLp.of_bound hqm lambda
    filter_upwards [ae_restrict_mem hQ] with z hz
    simpa only [Real.norm_eq_abs] using (hs z.1 hz.1).2 z.2 hz.2.1
  have hv : MemLp v 2 (volume.restrict Q) := by
    apply MemLp.of_bound hvm lambda
    filter_upwards [ae_restrict_mem hQ] with z hz
    simpa only [Real.norm_eq_abs] using
      (PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ (hs z.1 hz.1).1 (hs z.1 hz.1).2 hz.2.1)
  have hd : MemLp (fun z => (v z-q z)/τ) 2 (volume.restrict Q) := by
    convert (hv.sub hq).const_mul τ⁻¹ using 1
    funext z
    simp [div_eq_mul_inv,mul_comm]
  have hiq := hq.integrable_mul hd
  have hiv := hv.integrable_mul hd
  change Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict Q) at hiq
  change Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict Q) at hiv
  have hdiff := hq.sub hv
  have hisq : Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict Q) := by
    convert (hdiff.integrable_mul hdiff).const_mul τ⁻¹ using 1; ext z; simp [sq]
  refine ⟨hiq,hiv,hisq,?_⟩
  rw [← integral_sub hiv hisq]
  apply integral_congr_ae
  filter_upwards [] with z
  have ht : τ ≠ 0 := ne_of_gt hτ
  field_simp
  ring

end Wiener.Necessity

namespace Wiener.Necessity

private theorem compact_potential_forward_full_source_improper_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    (∀ c : ℝ,
      Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      (∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)) =
        (∫ z in B ×ˢ Ioo d.bottom c, v z * ((v z-q z)/τ)) -
          (∫ z in B ×ˢ Ioo d.bottom c, τ⁻¹ * (q z-v z)^2)) ∧
    ∃ a : ℝ, d.bottom < a ∧
      (∀ z ∈ B ×ˢ Ioo d.bottom a, q z = 0 ∧
        v z * ((v z-q z)/τ) = τ⁻¹ * (q z-v z)^2) ∧
      let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
      let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
      let A : ℝ := -(∫ x in B, (v (x,a))^2)/2
      let D : EReal := ⨆ c : ℝ, (S c : EReal)
      (∀ c > a, (∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)) = H c-S c) ∧
      Tendsto H atTop (𝓝 A) ∧ A ≤ 0 ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => ((∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ) : ℝ) : EReal))
        atTop (𝓝 ((A : EReal)-D)) ∧ (A : EReal)-D ≤ 0 := by
  dsimp only
  refine ⟨?_, compact_potential_forward_whole_time_improper_identity hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK⟩
  intro c
  exact compact_potential_forward_bottom_slab_identity hn p hp d lambda hlambda hτ c
    N x0 r s T hr hst hK

end Wiener.Necessity

namespace Wiener.Necessity

/-- A fixed early time strip separates from each later finite cylinder. -/
private theorem integral_cylinder_early_difference
    {n : ℕ} (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b a c : ℝ) (ha : b < a) (hc : a < c)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : IntegrableOn f (B ×ˢ Ioo b c)) :
    (∫ z in B ×ˢ Ioo b c, f z) - (∫ z in B ×ˢ Ioo a c, f z) =
      ∫ z in B ×ˢ Ioc b a, f z := by
  have hsub : B ×ˢ Ioo a c ⊆ B ×ˢ Ioo b c := fun _ hz => ⟨hz.1,ha.trans hz.2.1,hz.2.2⟩
  have hset : (B ×ˢ Ioo b c) \ (B ×ˢ Ioo a c) = B ×ˢ Ioc b a := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1.1,hz.1.2.1,?_⟩
      by_contra h
      exact hz.2 ⟨hz.1.1,lt_of_not_ge h,hz.1.2.2⟩
    · intro hz
      refine ⟨⟨hz.1,hz.2.1,lt_of_le_of_lt hz.2.2 hc⟩,?_⟩
      intro h
      exact (not_lt_of_ge hz.2.2) h.2.1
  have hd := setIntegral_sdiff (hB.prod measurableSet_Ioo) hf hsub
  rw [hset] at hd
  exact hd.symm

end Wiener.Necessity

namespace Wiener.Necessity

/-- The complete source time identity with each improper integral taken along
the same finite-slab exhaustion; the nonnegative square may have infinite mass. -/
private theorem compact_potential_forward_source_global_improper_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)
    let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, v z * ((v z-q z)/τ)
    let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, τ⁻¹ * (q z-v z)^2
    (∀ c : ℝ, Integrable (fun z => q z * ((v z-q z)/τ))
      (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ))
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2)
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧ J c = H c-S c) ∧
    (∀ᵐ x ∂volume.restrict B, ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      HasDerivAt (fun t => v (x,t)) ((v (x,t)-q (x,t))/τ) t) ∧
    (∀ a c : ℝ, d.bottom < a → a < c →
      (∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
        ∫ x in B, ((v (x,c))^2-(v (x,a))^2)/2) ∧
    ∃ A : ℝ, ∃ D : EReal,
      Tendsto H atTop (𝓝 A) ∧
      (∃ a : ℝ, d.bottom < a ∧ A = -(∫ x in B, (v (x,a))^2)/2 +
        ∫ z in B ×ˢ Ioc d.bottom a, τ⁻¹ * (q z-v z)^2) ∧
      Tendsto (fun c => ∫ x in B, (v (x,c))^2) atTop (𝓝 0) ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      (A : EReal)-D ≤ 0 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)
  let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, v z * ((v z-q z)/τ)
  let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, τ⁻¹ * (q z-v z)^2
  change (∀ c : ℝ, Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧ J c = H c-S c) ∧
    (∀ᵐ x ∂volume.restrict B, ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      HasDerivAt (fun t => v (x,t)) ((v (x,t)-q (x,t))/τ) t) ∧
    (∀ a c : ℝ, d.bottom < a → a < c →
      (∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
        ∫ x in B, ((v (x,c))^2-(v (x,a))^2)/2) ∧
    ∃ A : ℝ, ∃ D : EReal, Tendsto H atTop (𝓝 A) ∧
      (∃ a : ℝ, d.bottom < a ∧ A = -(∫ x in B, (v (x,a))^2)/2 +
        ∫ z in B ×ˢ Ioc d.bottom a, τ⁻¹ * (q z-v z)^2) ∧
      Tendsto (fun c => ∫ x in B, (v (x,c))^2) atTop (𝓝 0) ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧ (A : EReal)-D ≤ 0
  have hfull := compact_potential_forward_full_source_improper_identity hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK
  change (∀ c : ℝ, Integrable (fun z => q z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ)) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2) (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧ J c = H c-S c) ∧ _ at hfull
  refine ⟨hfull.1, ?_, ?_, ?_⟩
  · have hd := compact_potential_forward_time_dissipation_source hn p hp d lambda hlambda hτ
    filter_upwards [hd] with x hx
    filter_upwards [hx] with t ht
    exact ht.1
  · intro a c ha hac
    exact compact_potential_forward_spacetime_endpoint hn p hp d lambda hlambda hτ a c ha hac
  obtain ⟨a,ha,_hzero,hpair,hHa,_hA,_hmono,_hSa,hJa,hneg⟩ := hfull.2
  let Ha : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)
  let Sa : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo a c, τ⁻¹ * (q z-v z)^2
  let A₀ : ℝ := -(∫ x in B, (v (x,a))^2)/2
  let D₀ : EReal := ⨆ c : ℝ, (Sa c : EReal)
  change Tendsto Ha atTop (𝓝 A₀) at hHa
  change Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A₀ : EReal)-D₀)) at hJa
  change (A₀ : EReal)-D₀ ≤ 0 at hneg
  change ∀ c > a, J c = Ha c-Sa c at hpair
  let C : ℝ := ∫ z in B ×ˢ Ioc d.bottom a, τ⁻¹ * (q z-v z)^2
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
  have hSoffset (c : ℝ) (hc : a < c) : S c = Sa c + C := by
    have hh := integral_cylinder_early_difference B hB d.bottom a c ha hc
      (fun z => τ⁻¹ * (q z-v z)^2) (hfull.1 c).2.2.1
    change S c-Sa c = C at hh
    linarith
  have hHoffset (c : ℝ) (hc : a < c) : H c = Ha c + C := by
    have hh := (hfull.1 c).2.2.2
    have hj := hpair c hc
    have hs := hSoffset c hc
    linarith
  have hHlim : Tendsto H atTop (𝓝 (A₀+C)) := by
    apply (hHa.add_const C).congr'
    filter_upwards [eventually_gt_atTop a] with c hc
    exact (hHoffset c hc).symm
  have hSmono : Monotone S := by
    intro c₁ c₂ hcc
    apply setIntegral_mono_set (hfull.1 c₂).2.2.1
    · exact Filter.Eventually.of_forall (fun z => mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))
    · exact Filter.Eventually.of_forall (fun z hz => ⟨hz.1,hz.2.1,lt_of_lt_of_le hz.2.2 hcc⟩)
  let D : EReal := ⨆ c : ℝ, (S c : EReal)
  have hSlim : Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) :=
    tendsto_atTop_iSup (fun _ _ h => EReal.coe_le_coe_iff.mpr (hSmono h))
  have hAcoe := EReal.tendsto_coe.mpr hHlim
  have hpairlim := hAcoe.prodMk_nhds hSlim.neg
  have hadd : ContinuousAt (fun z : EReal × EReal => z.1+z.2) ((A₀+C : ℝ),-D) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hJlim : Tendsto (fun c => (J c : EReal)) atTop (𝓝 (((A₀+C : ℝ) : EReal)-D)) := by
    have hh := hadd.tendsto.comp hpairlim
    apply hh.congr'
    filter_upwards [] with c
    rw [(hfull.1 c).2.2.2,EReal.coe_sub]
    rfl
  have hJnonpos : ((A₀+C : ℝ) : EReal)-D ≤ 0 := by
    have heq := tendsto_nhds_unique hJlim hJa
    rw [heq]
    exact hneg
  have hterminal := compact_potential_height_forward_terminal_square_tendsto_zero hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK
  change Tendsto (fun c => ∫ x in B, (v (x,c))^2) atTop (𝓝 0) at hterminal
  exact ⟨A₀+C,D,hHlim,⟨a,ha,rfl⟩,hterminal,hSmono,hSlim,hJlim,hJnonpos⟩

end Wiener.Necessity

namespace Wiener.Necessity

/-- The actual height difference and its forward average converge to zero
uniformly in the source ball along the future tail. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_height_forward_uniform_tail
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ x ∈ PParabolic.euclideanBall d.radius, |q (x,t)| ≤ ε ∧ |v (x,t)| ≤ ε := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let P₁ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let P₂ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * P₁ z - P₂ z
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ x ∈ B, |q (x,t)| ≤ ε ∧ |v (x,t)| ≤ ε
  let S₁ : ℝ → ℝ := fun t => sSup ((fun x : PParabolic.Space n => P₁ (x,t)) '' B)
  let S₂ : ℝ → ℝ := fun t => sSup ((fun x : PParabolic.Space n => P₂ (x,t)) '' B)
  have hS₁ : Tendsto S₁ atTop (𝓝 0) := (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp dOne).2
  have hS₂ : Tendsto S₂ atTop (𝓝 0) := (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp dLambda).2
  have hb₁ := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp dOne).2
  have hb₂ := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp dLambda).2
  have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  change ∀ x ∈ B, AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
    ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda at hs
  intro ε hε
  obtain ⟨T₁,hT₁⟩ := Metric.tendsto_atTop.mp hS₁ (ε/2) (by positivity)
  obtain ⟨T₂,hT₂⟩ := Metric.tendsto_atTop.mp hS₂ (ε/2) (by positivity)
  let U : ℝ := max (max T₁ T₂) d.top + 1
  have hU₁ : T₁ ≤ U := by dsimp [U]; have h := le_max_left T₁ T₂; have h' := le_max_left (max T₁ T₂) d.top; linarith
  have hU₂ : T₂ ≤ U := by dsimp [U]; have h := le_max_right T₁ T₂; have h' := le_max_left (max T₁ T₂) d.top; linarith
  have hUtop : d.top < U := by dsimp [U]; have h := le_max_right (max T₁ T₂) d.top; linarith
  have hUb : d.bottom < U := d.bottom_lt_top.trans hUtop
  have hq (x : PParabolic.Space n) (hx : x ∈ B) (t : ℝ) (ht : U < t) : |q (x,t)| ≤ ε := by
    have htp : d.top < t := hUtop.trans ht
    have hp₁ := hb₁ (x,t) ⟨hx,htp⟩
    have hp₂ := hb₂ (x,t) ⟨hx,htp⟩
    have hbd₁ : BddAbove ((fun x : PParabolic.Space n => P₁ (x,t)) '' B) := by
      refine ⟨1,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (hb₁ (y,t) ⟨hy,htp⟩).2
    have hbd₂ : BddAbove ((fun x : PParabolic.Space n => P₂ (x,t)) '' B) := by
      refine ⟨lambda,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (hb₂ (y,t) ⟨hy,htp⟩).2
    have hle₁ : P₁ (x,t) ≤ S₁ t := le_csSup hbd₁ ⟨x,hx,rfl⟩
    have hle₂ : P₂ (x,t) ≤ S₂ t := le_csSup hbd₂ ⟨x,hx,rfl⟩
    have ht₁ : |S₁ t| < ε/2 := by simpa only [Real.dist_eq,sub_zero] using hT₁ t (hU₁.trans ht.le)
    have ht₂ : |S₂ t| < ε/2 := by simpa only [Real.dist_eq,sub_zero] using hT₂ t (hU₂.trans ht.le)
    have hsmall₁ : P₁ (x,t) < ε/2 := hle₁.trans_lt (abs_lt.mp ht₁).2
    have hsmall₂ : P₂ (x,t) < ε/2 := hle₂.trans_lt (abs_lt.mp ht₂).2
    have hmul : lambda * P₁ (x,t) ≤ P₁ (x,t) := by nlinarith [mul_nonneg (sub_nonneg.mpr hlambda.2) hp₁.1]
    change |lambda * P₁ (x,t) - P₂ (x,t)| ≤ ε
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hlambda.1.le hp₁.1]
  filter_upwards [eventually_gt_atTop U] with t ht x hx
  refine ⟨hq x hx t ht,?_⟩
  have hm : AEStronglyMeasurable (fun s => q (x,s)) (volume.restrict (Ioi U)) :=
    (hs x hx).1.mono_measure (Measure.restrict_mono_set volume (fun _ hz => hUb.trans hz))
  exact PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ hm (hq x hx) ht

end Wiener.Necessity

namespace Wiener.Necessity

/-- Uniform tail decay makes a uniformly bounded one-unit transition
integral vanish on a bounded spatial set. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero
    {n : ℕ} (B : Set (PParabolic.Space n)) (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (f : PParabolic.Space n × ℝ → ℝ) (chi : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hchi : ∀ T t, |chi T t| ≤ C)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ B, |f (x,t)| ≤ ε) :
    Tendsto (fun T => ∫ z in B ×ˢ Ioo T (T+1), chi T z.2 * f z) atTop (𝓝 0) := by
  let M : ℝ := volume.real B
  have hM : 0 ≤ M := measureReal_nonneg
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := ε / (2*(C+1)*(M+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hf δ hδ)
  refine ⟨T₀,?_⟩
  intro T hTT
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo T (T+1)
  have hQbound : Bornology.IsBounded Q := hB.prod isCompact_Icc.isBounded |>.subset
    (Set.prod_mono (subset_refl B) Ioo_subset_Icc_self)
  let ν := volume.restrict Q
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hQbound.measure_lt_top.ne
  have hmeasure : ν.real univ = M := by
    dsimp [ν,Measure.real,M,Q]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  have hpoint : ∀ᵐ z ∂ν, ‖chi T z.2 * f z‖ ≤ C*δ := by
    filter_upwards [ae_restrict_mem (hBm.prod measurableSet_Ioo)] with z hz
    have hzf : |f z| ≤ δ := hT₀ z.2 (hTT.trans hz.2.1.le) z.1 hz.1
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hchi T z.2) hzf (abs_nonneg _) hC
  have hnorm := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [hmeasure] at hnorm
  have hprod : C*M ≤ (C+1)*(M+1) := by nlinarith
  have hδeq : δ * (2*(C+1)*(M+1)) = ε := by dsimp [δ]; field_simp
  rw [Real.dist_eq,sub_zero]
  change |∫ z, chi T z.2 * f z ∂ν| < ε
  rw [← Real.norm_eq_abs]
  have hineq : C*δ*M ≤ δ*((C+1)*(M+1)) := by nlinarith
  nlinarith

end Wiener.Necessity

namespace Wiener.Necessity

/-- The literal time-contribution density decays uniformly on the
spatial ball, without global L² time integrability. -/
private theorem compact_potential_time_density_uniform_tail
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ x ∈ PParabolic.euclideanBall d.radius, |q (x,t) * ((v (x,t)-q (x,t))/τ)| ≤ ε := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ x ∈ PParabolic.euclideanBall d.radius, |q (x,t) * ((v (x,t)-q (x,t))/τ)| ≤ ε
  intro ε hε
  let δ : ℝ := min 1 (ε / (4*(τ⁻¹+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδbound : δ ≤ ε / (4*(τ⁻¹+1)) := min_le_right _ _
  have hinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hδmul : δ * (4*(τ⁻¹+1)) ≤ ε := by
    exact (le_div_iff₀ (by positivity : 0 < 4*(τ⁻¹+1))).mp hδbound
  filter_upwards [PParabolic.Capacity.Internal.Necessity.compact_potential_height_forward_uniform_tail hn p hp d lambda hlambda hτ δ hδ] with t ht x hx
  obtain ⟨hq,hv⟩ := ht x hx
  have hd : |v (x,t)-q (x,t)| ≤ 2*δ := by
    exact (abs_sub _ _).trans (by linarith)
  have hmul : |q (x,t)| * |v (x,t)-q (x,t)| ≤ 2*δ := by
    have hh := mul_le_mul hq hd (abs_nonneg _) hδ.le
    nlinarith
  rw [abs_mul,abs_div,abs_of_pos hτ,div_eq_mul_inv]
  nlinarith

end Wiener.Necessity

namespace Wiener.Necessity

/-- Any uniformly bounded terminal cutoff has vanishing transition-strip
error for the actual height-potential time contribution. -/
private theorem compact_potential_time_cutoff_error_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (chi : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hchi : ∀ T t, |chi T t| ≤ C) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
      chi T z.2 * (q z * ((v z-q z)/τ))) atTop (𝓝 0) := by
  dsimp only
  apply PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet _ chi C hC hchi
  exact compact_potential_time_density_uniform_tail hn p hp d lambda hlambda hτ

end Wiener.Necessity

namespace Wiener.Necessity

/-- The stated derivative bound and terminal plateaus give a uniform bound
for every member of the smooth cutoff family. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two
    (chi : ℝ → ℝ → ℝ)
    (hchi : ∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T))
    (hleft : ∀ T t, t ≤ T → chi T t = 1)
    (hright : ∀ T t, T+1 ≤ t → chi T t = 0)
    (hder : ∀ T t, |deriv (chi T) t| ≤ 2) :
    ∀ T t, |chi T t| ≤ 2 := by
  intro T t
  by_cases hL : t ≤ T
  · rw [hleft T t hL]; norm_num
  by_cases hR : T+1 ≤ t
  · rw [hright T t hR]; norm_num
  have htT : T < t := lt_of_not_ge hL
  have htR : t < T+1 := lt_of_not_ge hR
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := chi T) (s := Icc T (T+1)) (x := T+1) (y := t) (C := 2)
    (fun x _ => (hchi T).differentiable (by simp) x)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hder T x)
    (convex_Icc T (T+1)) ⟨by linarith,le_rfl⟩ ⟨htT.le,htR.le⟩
  rw [hright T (T+1) le_rfl, sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : t-(T+1) ≤ 0)] at hdiff
  nlinarith

end Wiener.Necessity

namespace Wiener.Necessity

/-- A smooth terminal cutoff equals the hard finite-slab integral plus its
explicit one-unit transition-strip contribution. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integral_decomposition
    {n : ℕ} (B : Set (PParabolic.Space n)) (hB : MeasurableSet B) (b T : ℝ) (hbT : b < T)
    (f : PParabolic.Space n × ℝ → ℝ) (chi : ℝ → ℝ)
    (hc : Continuous chi) (hbound : ∀ t, |chi t| ≤ 2)
    (hleft : ∀ t, t ≤ T → chi t = 1)
    (hf : IntegrableOn f (B ×ˢ Ioo b (T+1))) :
    (∫ z in B ×ˢ Ioo b (T+1), chi z.2 * f z) =
      (∫ z in B ×ˢ Ioo b (T+1), f z) +
      ∫ z in B ×ˢ Ioo T (T+1), (chi z.2-1) * f z := by
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo b (T+1)
  let R : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo T (T+1)
  have hm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => chi z.2) (volume.restrict Q) :=
    (hc.comp continuous_snd).aestronglyMeasurable
  have hw : IntegrableOn (fun z : PParabolic.Space n × ℝ => chi z.2 * f z) Q := by
    have h := hf.bdd_mul hm (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hbound z.2)
    exact h.congr (Filter.Eventually.of_forall fun _ => rfl)
  have hsub : R ⊆ Q := fun _ hz => ⟨hz.1,hbT.trans hz.2.1,hz.2.2⟩
  have hzero : ∀ᵐ z ∂volume, z ∈ Q \ R → (chi z.2-1)*f z = 0 := by
    filter_upwards [] with z hz
    have hle : z.2 ≤ T := by
      by_contra h
      exact hz.2 ⟨hz.1.1,lt_of_not_ge h,hz.1.2.2⟩
    rw [hleft z.2 hle,sub_self,zero_mul]
  have hrestrict : (∫ z in Q, (chi z.2-1)*f z) = ∫ z in R, (chi z.2-1)*f z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioo).nullMeasurableSet hsub hzero
  have heq : (∫ z in Q, (chi z.2-1)*f z) =
      (∫ z in Q, chi z.2*f z) - ∫ z in Q, f z := by
    rw [← integral_sub hw hf]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  change (∫ z in Q, chi z.2*f z) = (∫ z in Q, f z) + ∫ z in R, (chi z.2-1)*f z
  linarith

end Wiener.Necessity

namespace Wiener.Necessity

/-- The quadratic endpoint density decays uniformly on the source ball. -/
private theorem compact_potential_forward_square_uniform_tail
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ x ∈ PParabolic.euclideanBall d.radius, |(v (x,t))^2| ≤ ε := by
  dsimp only
  intro ε hε
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  filter_upwards [PParabolic.Capacity.Internal.Necessity.compact_potential_height_forward_uniform_tail hn p hp d lambda hlambda hτ δ hδ] with t ht x hx
  have hv := (ht x hx).2
  have hv0 : 0 ≤ |(τ⁻¹ * ∫ s in Ioi t,
      (lambda * (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle {d with height := 1, height_pos := by norm_num}) (x,s)).toReal -
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle {d with height := lambda, height_pos := hlambda.1}) (x,s)).toReal) *
        Real.exp ((t-s)/τ))| := abs_nonneg _
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (τ⁻¹ * ∫ s in Ioi t,
      (lambda * (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle {d with height := 1, height_pos := by norm_num}) (x,s)).toReal -
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle {d with height := lambda, height_pos := hlambda.1}) (x,s)).toReal) *
        Real.exp ((t-s)/τ))]

end Wiener.Necessity

namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_forward_source_smooth_cutoff_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (chi : ℝ → ℝ → ℝ)
    (hchi : ∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T))
    (hleft : ∀ T t, t ≤ T → chi T t = 1)
    (hright : ∀ T t, T+1 ≤ t → chi T t = 0)
    (hder : ∀ T t, |deriv (chi T) t| ≤ 2) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)
    let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, v z * ((v z-q z)/τ)
    let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, τ⁻¹ * (q z-v z)^2
    let E : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo T (T+1),
      (chi T z.2-1) * (q z * ((v z-q z)/τ))
    let K : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo d.bottom (T+1),
      chi T z.2 * (q z * ((v z-q z)/τ))
    (∀ T > d.bottom,
      Integrable (fun z => chi T z.2 * (q z * ((v z-q z)/τ)))
        (volume.restrict (B ×ˢ Ioo d.bottom (T+1))) ∧
      Integrable (fun z => (chi T z.2-1) * (q z * ((v z-q z)/τ)))
        (volume.restrict (B ×ˢ Ioo T (T+1))) ∧
      Integrable (fun z => deriv (chi T) z.2 * (v z)^2)
        (volume.restrict (B ×ˢ Ioo T (T+1)))) ∧
    (∀ T > d.bottom, K T = J (T+1) + E T) ∧
    Tendsto E atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ z in B ×ˢ Ioo T (T+1),
      deriv (chi T) z.2 * (v z)^2) atTop (𝓝 0) ∧
    (∀ c : ℝ, Integrable (fun z => q z * ((v z-q z)/τ))
      (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ))
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2)
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧ J c = H c-S c) ∧
    (∀ᵐ x ∂volume.restrict B, ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      HasDerivAt (fun t => v (x,t)) ((v (x,t)-q (x,t))/τ) t) ∧
    (∀ a c : ℝ, d.bottom < a → a < c →
      (∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
        ∫ x in B, ((v (x,c))^2-(v (x,a))^2)/2) ∧
    ∃ A : ℝ, ∃ D : EReal,
      Tendsto H atTop (𝓝 A) ∧
      (∃ a : ℝ, d.bottom < a ∧ A = -(∫ x in B, (v (x,a))^2)/2 +
        ∫ z in B ×ˢ Ioc d.bottom a, τ⁻¹ * (q z-v z)^2) ∧
      Tendsto (fun c => ∫ x in B, (v (x,c))^2) atTop (𝓝 0) ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      Tendsto (fun T => (K T : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      (A : EReal)-D ≤ 0 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let F : PParabolic.Space n × ℝ → ℝ := fun z => q z * ((v z-q z)/τ)
  let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, F z
  let E : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo T (T+1), (chi T z.2-1) * F z
  let K : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo d.bottom (T+1), chi T z.2 * F z
  have hbase := Wiener.Necessity.compact_potential_forward_source_global_improper_identity hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hchi hleft hright hder
  have hcut (t : ℝ) (ht : d.bottom < t) : K t = J (t+1)+E t := by
    have hf := (Wiener.Necessity.compact_potential_forward_bottom_slab_identity hn p hp d lambda hlambda hτ (t+1)
      N x0 r s T hr hst hK).1
    change IntegrableOn F (B ×ˢ Ioo d.bottom (t+1)) at hf
    exact PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integral_decomposition B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
      d.bottom t ht F (chi t) (hchi t).continuous (hbound t) (hleft t) hf
  have hint (t : ℝ) (ht : d.bottom < t) :
      Integrable (fun z => chi t z.2 * F z) (volume.restrict (B ×ˢ Ioo d.bottom (t+1))) ∧
      Integrable (fun z => (chi t z.2-1) * F z) (volume.restrict (B ×ˢ Ioo t (t+1))) ∧
      Integrable (fun z => deriv (chi t) z.2 * (v z)^2) (volume.restrict (B ×ˢ Ioo t (t+1))) := by
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo t (t+1)
    have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo
    have hsub : Q ⊆ B ×ˢ Ioo d.bottom (t+1) := fun _ hz => ⟨hz.1,ht.trans hz.2.1,hz.2.2⟩
    have hf := (Wiener.Necessity.compact_potential_forward_bottom_slab_identity hn p hp d lambda hlambda hτ (t+1)
      N x0 r s T hr hst hK).1
    change Integrable F (volume.restrict (B ×ˢ Ioo d.bottom (t+1))) at hf
    have hchiM : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => chi t z.2)
        (volume.restrict (B ×ˢ Ioo d.bottom (t+1))) :=
      ((hchi t).continuous.comp continuous_snd).aestronglyMeasurable
    have hk := hf.bdd_mul hchiM (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hbound t z.2)
    have hfQ := hf.mono_measure (Measure.restrict_mono_set volume hsub)
    have hcm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => chi t z.2-1) (volume.restrict Q) :=
      (((hchi t).continuous.comp continuous_snd).sub continuous_const).aestronglyMeasurable
    have hce := hfQ.bdd_mul (c := 3) hcm (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      have hh := abs_sub (chi t z.2) 1
      have hb := hbound t z.2
      norm_num at hh ⊢
      linarith)
    have hcont := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
      N x0 r s T hr hst hK (fun _ => 1) continuous_const).1
    change ContinuousOn v (PParabolic.Capacity.continuation d) at hcont
    have hQcont : Q ⊆ PParabolic.Capacity.continuation d := fun _ hz => ⟨hz.1,ht.trans hz.2.1⟩
    have hvm : AEStronglyMeasurable v (volume.restrict Q) := (hcont.mono hQcont).aestronglyMeasurable hQ
    have hQbound : Bornology.IsBounded Q :=
      (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
    let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbound.measure_lt_top.ne
    have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
    change ∀ x ∈ B, AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
      ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda at hs
    have hv : MemLp v 2 (volume.restrict Q) := by
      apply MemLp.of_bound hvm lambda
      filter_upwards [ae_restrict_mem hQ] with z hz
      simpa only [Real.norm_eq_abs] using
        (PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ (hs z.1 hz.1).1 (hs z.1 hz.1).2 (ht.trans hz.2.1))
    have hv2 : Integrable (fun z => (v z)^2) (volume.restrict Q) := by
      convert hv.integrable_mul hv using 1; ext z; simp [sq]
    have hdm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => deriv (chi t) z.2) (volume.restrict Q) :=
      (((hchi t).continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
    have hd := hv2.bdd_mul (c := 2) hdm (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hder t z.2)
    exact ⟨hk.congr (Filter.Eventually.of_forall fun _ => rfl),
      hce.congr (Filter.Eventually.of_forall fun _ => rfl),
      hd.congr (Filter.Eventually.of_forall fun _ => rfl)⟩
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := Wiener.Necessity.compact_potential_time_cutoff_error_tendsto_zero hn p hp d lambda hlambda hτ
      (fun T t => chi T t-1) 3 (by norm_num) (by
        intro T t
        have hh := abs_sub (chi T t) 1
        have hb := hbound T t
        norm_num at hh ⊢
        linarith)
    change Tendsto E atTop (𝓝 0) at h
    exact h
  have hderror : Tendsto (fun t => ∫ z in B ×ˢ Ioo t (t+1),
      deriv (chi t) z.2 * (v z)^2) atTop (𝓝 0) := by
    apply PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero B (PParabolic.Analysis.isBounded_euclideanBall d.radius)
      (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet (fun z => (v z)^2)
      (fun t s => deriv (chi t) s) 2 (by norm_num) hder
    exact Wiener.Necessity.compact_potential_forward_square_uniform_tail hn p hp d lambda hlambda hτ
  refine ⟨hint,hcut,hE,hderror,hbase.1,hbase.2.1,hbase.2.2.1,?_⟩
  obtain ⟨A,D,hH,hpin,hterminal,hmono,hS,hJ,hsign⟩ := hbase.2.2.2
  refine ⟨A,D,hH,hpin,hterminal,hmono,hS,hJ,?_,hsign⟩
  have hshift : Tendsto (fun t : ℝ => t+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hJshift : Tendsto (fun t => (J (t+1) : EReal)) atTop (𝓝 ((A : EReal)-D)) := hJ.comp hshift
  have hEe : Tendsto (fun t => (E t : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa using EReal.tendsto_coe.mpr hE
  have hadd : ContinuousAt (fun z : EReal × EReal => z.1+z.2) (((A : EReal)-D), (0 : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))
  have hsum := hadd.tendsto.comp (hJshift.prodMk_nhds hEe)
  change Tendsto (fun t => (J (t+1) : EReal)+(E t : EReal)) atTop
    (𝓝 (((A : EReal)-D)+(0 : EReal))) at hsum
  have hsum' : Tendsto (fun t => (J (t+1) : EReal)+(E t : EReal)) atTop
      (𝓝 ((A : EReal)-D)) := by simpa using hsum
  apply hsum'.congr'
  filter_upwards [eventually_gt_atTop d.bottom] with t ht
  change (J (t+1) : EReal)+(E t : EReal) = (K t : EReal)
  rw [hcut t ht,EReal.coe_add]

end Wiener.Necessity
