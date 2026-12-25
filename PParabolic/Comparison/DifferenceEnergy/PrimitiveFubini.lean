/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.TimePower
public import PParabolic.Comparison.DifferenceEnergy.AverageRange
public import PParabolic.Comparison.DifferenceEnergy.PowerIntegrability
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener

/-- A measurable product representative turns the actual almost-everywhere
section bounds into a joint bound by applying Fubini to the measurable product representative. -/
theorem _root_.PParabolic.Comparison.Internal.ae_product_range_of_sections {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν)) {A : ℝ}
    (hb : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ f (x,t) ∧ f (x,t) ≤ A) :
    ∀ᵐ y ∂μ.prod ν, 0 ≤ f y ∧ f y ≤ A := by
  let g := hf.mk f
  have hgm : Measurable g := hf.stronglyMeasurable_mk.measurable
  have heq : f =ᵐ[μ.prod ν] g := hf.ae_eq_mk
  have heqs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae heq)
  have hgb : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ g (x,t) ∧ g (x,t) ≤ A := by
    filter_upwards [hb,heqs] with t ht he
    filter_upwards [ht,he] with x hx hex
    rwa [← hex]
  have hset : MeasurableSet {y | 0 ≤ g y ∧ g y ≤ A} :=
    (measurableSet_le measurable_const hgm).inter (measurableSet_le hgm measurable_const)
  have hg := (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hgb)
  filter_upwards [hg,heq] with y hy hey
  rwa [hey]

/-- The actual fiberwise power primitive integrates over an arbitrary spatial
set. Both product integrability and both Fubini interchanges are proved here. -/
theorem _root_.PParabolic.Comparison.Internal.integral_steklov_power_product {n : ℕ} (D : Set (PParabolic.Space n))
    {f : PParabolic.Space n × ℝ → ℝ} {eta : ℝ → ℝ} {a c h ell A : ℝ}
    (hf : MemLp f 2 ((volume.restrict D).prod volume))
    (hb : ∀ᵐ y ∂(volume.restrict D).prod volume, 0 ≤ f y ∧ f y ≤ A)
    (hh : 0 < h) (hell : 2 ≤ ell) (heta : ContDiff ℝ ∞ eta)
    (hc : HasCompactSupport eta) (hs : tsupport eta ⊆ Ioo a c) :
    let wh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
    let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
    Integrable (fun y => qh y * (ell*(wh y)^(ell-1)) * eta y.2)
      ((volume.restrict D).prod volume) ∧
    Integrable (fun y => (wh y)^ell * deriv eta y.2)
      ((volume.restrict D).prod volume) ∧
    (∫ t, ∫ x in D, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t) =
      -(∫ t, ∫ x in D, (wh (x,t))^ell * deriv eta t) := by
  dsimp only
  let wh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
  let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
  have hw : MemLp wh 2 ((volume.restrict D).prod volume) := PParabolic.Comparison.Internal.memLp_two_raw_average _ hf hh
  have hq : MemLp qh 2 ((volume.restrict D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hf h
  have hwb : ∀ᵐ y ∂(volume.restrict D).prod volume, 0 ≤ wh y ∧ wh y ≤ A :=
    PParabolic.Comparison.Internal.ae_product_range_of_sections _ _ hw.aestronglyMeasurable
      (Eventually.of_forall (PParabolic.Comparison.Internal.raw_moving_average_range (volume.restrict D) f hf.aestronglyMeasurable A hb hh))
  have hd : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have heB : ∀ t, ‖eta t‖ ≤ B := fun t => hB (mem_range_self t)
  have hdC : ∀ t, ‖deriv eta t‖ ≤ C := fun t => hC (mem_range_self t)
  have hi := PParabolic.Comparison.Internal.integrable_power_pairings ((volume.restrict D).prod volume) hw hq hell hwb
    (heta.continuous.comp continuous_snd).aestronglyMeasurable
    (hd.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun y => heB y.2) (Eventually.of_forall fun y => hdC y.2)
  refine ⟨hi.1,hi.2,?_⟩
  calc
    _ = ∫ x in D, ∫ t, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t :=
      (integral_integral_swap hi.1).symm
    _ = ∫ x in D, -(∫ t, (wh (x,t))^ell*deriv eta t) := by
      apply integral_congr_ae
      exact PParabolic.Comparison.Internal.LocalEnergy.Weak.Testing.ae_integral_steklov_power_time D hf hh hell heta hs
    _ = -(∫ x in D, ∫ t, (wh (x,t))^ell*deriv eta t) := integral_neg _
    _ = _ := congrArg Neg.neg (integral_integral_swap hi.2)
end Wiener
