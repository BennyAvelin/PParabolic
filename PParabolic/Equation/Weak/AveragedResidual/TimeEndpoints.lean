/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Analysis.PositivePartEnergy
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! The backward capped time chain and the two cap-removal passages in
 -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing


/-- The literal backward capped temporal pairing is genuinely integrable. -/
private theorem intervalIntegrable_backward_capped_time (p : PParabolic.Exponent) {f : ℝ → ℝ}
    (hf : MemLp f p.q volume) (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (k a b h : ℝ) (hh : 0 < h) :
    IntervalIntegrable (fun t => h⁻¹*(f t-f (t-h))*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*q t) volume a b := by
  have hi (r s : ℝ) : IntervalIntegrable f volume r s :=
    intervalIntegrable_iff.mpr (((hf.locallyIntegrable Fact.out).integrableOn_isCompact
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hs : IntervalIntegrable (fun t => f (t-h)) volume a b := by
    simpa only [neg_neg, ← sub_eq_add_neg, sub_neg_eq_add, sub_add_cancel] using
      (hi (a+(-h)) (b+(-h))).comp_add_right (-h)
  have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_backwardTimeAverage p hf hh)
  have hint := ((hi a b).sub hs).const_mul h⁻¹
  convert hint.mul_continuousOn (hc.mul hq.continuous).continuousOn using 1
  funext t
  change h⁻¹*(f t-f (t-h))*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*q t =
    (h⁻¹*(f t-f (t-h)))*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*q t)
  ring

/-- The source scalar time chain for the literal backward average. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_backward_capped_time (p : PParabolic.Exponent) {f : ℝ → ℝ}
    (hf : MemLp f p.q volume) (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (k a b h : ℝ) (hh : 0 < h) :
    (∫ t in a..b, h⁻¹*(f t-f (t-h))*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*q t) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f b)*q b-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a)*q a-
      ∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv q t := by
  let fr := fun r : ℝ => f (-r)
  let qr := fun r : ℝ => q (-r)
  have hfr : MemLp fr p.q volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hqr : ContDiff ℝ 1 qr := hq.comp contDiff_neg
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time (a := -b) (b := -a)
    (hfr.locallyIntegrable Fact.out) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff k) hh
    hqr.contDiffOn.absolutelyContinuousOnInterval
  have hder : deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k :=
    funext fun r => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt k r).deriv
  have hqrder : deriv qr = fun r => -deriv q (-r) :=
    funext fun r => deriv_comp_neg q r
  have havg (r : ℝ) : PParabolic.Analysis.Internal.movingTimeAverage h fr r = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (-r) := by
    simpa only [neg_neg] using (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h f (-r)).symm
  simp only [hder,hqrder,havg,fr,qr,neg_neg] at ht
  have hl : (∫ r in -b..-a, h⁻¹*(f (-(r+h))-f (-r))*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (-r))*q (-r)) =
      -(∫ t in a..b, h⁻¹*(f t-f (t-h))*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*q t) := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := b)
      (fun r => h⁻¹*(f (-(r+h))-f (-r))*
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (-r))*q (-r)),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [neg_neg]
    rw [show -(-t+h) = t-h by ring]
    ring
  have hr : (∫ r in -b..-a, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (-r)) *
      -deriv q (-r)) =
      -(∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv q t) := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := b)
      (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (-r)) * -deriv q (-r)),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [neg_neg,mul_neg]
  rw [hl,hr] at ht
  linarith only [ht]

/-- Genuine L2 positive parts permit the real quadratic cap passage. -/
private theorem tendsto_integral_cappedPositiveEnergy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : MemLp (fun x => max (f x) 0) 2 μ) :
    Tendsto (fun j : ℕ => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j : ℝ)+1) (f x) ∂μ) atTop
      (𝓝 (∫ x, (max (f x) 0)^2/2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => (max (f x) 0)^2/2)
  · intro j
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ((j : ℝ)+1)).continuous.comp_aestronglyMeasurable hf
  · exact hp.integrable_sq.div_const 2
  · intro j
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg (by positivity) _)]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic (by positivity) _
  · filter_upwards [] with x
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedPositiveEnergy (f x)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

/-- The original integrable flux pairing recovers its full positive-set
integral when the truncation cap tends to infinity. -/
private theorem tendsto_integral_capped_dissipation
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {d A : α → ℝ}
    (hd : AEStronglyMeasurable d μ) (hA : Integrable A μ) :
    Tendsto (fun j : ℕ => ∫ x,
      (if 0 < d x ∧ d x < (j : ℝ)+1 then A x else 0) ∂μ) atTop
      (𝓝 (∫ x, (if 0 < d x then A x else 0) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
  · intro j
    have hm := hA.1.indicator₀ (hd.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Ioo (a := 0) (b := (j : ℝ)+1)))
    have he : ((d ⁻¹' Ioo 0 ((j : ℝ)+1)).indicator A) =
        (fun x => if 0 < d x ∧ d x < (j : ℝ)+1 then A x else 0) := by
      funext x
      by_cases hx : 0 < d x ∧ d x < (j : ℝ)+1
      · rw [Set.indicator_of_mem (s := d ⁻¹' Ioo 0 ((j : ℝ)+1)) (a := x) hx,if_pos hx]
      · rw [Set.indicator_of_notMem (s := d ⁻¹' Ioo 0 ((j : ℝ)+1)) (a := x) hx,if_neg hx]
    rwa [he] at hm
  · exact hA.norm
  · intro j
    filter_upwards [] with x
    split_ifs <;> simp only [norm_zero,norm_nonneg,le_refl]
  · filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (d x))] with j hj
    simp only [hj,and_true]

/-- The terminal cap passage on the actual H carrier recovers exactly the
positive-part quadratic energy. -/
private theorem tendsto_integral_cappedPositiveEnergy_Lp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    Tendsto (fun j : ℕ => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j : ℝ)+1) (u x) ∂μ) atTop
      (𝓝 (PParabolic.Analysis.Internal.Analysis.positivePartEnergy u 0)) := by
  have hm : MemLp (fun x => max (u x) 0) 2 μ :=
    (memLp_congr_ae (Lp.coeFn_posPart u)).mp (Lp.memLp (Lp.posPart u))
  have ht := tendsto_integral_cappedPositiveEnergy (Lp.memLp u).aestronglyMeasurable hm
  have he : (∫ x, (max (u x) 0)^2/2 ∂μ) = PParabolic.Analysis.Internal.Analysis.positivePartEnergy u 0 := by
    rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral_max]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx]
    simp only [Pi.zero_apply,sub_zero]
    ring
  rwa [he] at ht

end Wiener.LocalEnergy.Weak.Testing
