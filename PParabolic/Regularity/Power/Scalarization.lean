/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Genuine Fubini scalarization of the absorbed space-time energy density. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace Wiener.LocalEnergy.Power

/-- Integrability and exact scalar-time form of the four actual L1 densities.
Both sides are genuine integrals; all multiplication and Fubini hypotheses
are proved from the density integrabilities and the actual compact test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integral_absorbed_density {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {e g r s : α × ℝ → ℝ} (he : Integrable e (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) (hr : Integrable r (μ.prod ν))
    (hs : Integrable s (μ.prod ν)) (A B C den : ℝ)
    {theta : ℝ → ℝ} (htheta : ContDiff ℝ ∞ theta) (hctheta : HasCompactSupport theta) :
    Integrable (fun y => -(e y / den) * deriv theta y.2 +
      theta y.2 * (A*g y-B*r y-C*s y)) (μ.prod ν) ∧
    (∫ y, -(e y / den) * deriv theta y.2 + theta y.2 * (A*g y-B*r y-C*s y) ∂μ.prod ν) =
      (∫ t, theta t * (A*(∫ x, g (x,t) ∂μ)-B*(∫ x, r (x,t) ∂μ)-C*(∫ x, s (x,t) ∂μ)) ∂ν) -
        ∫ t, ((∫ x, e (x,t) ∂μ) / den) * deriv theta t ∂ν := by
  obtain ⟨K, hK⟩ := htheta.continuous.norm.bddAbove_range_of_hasCompactSupport hctheta.norm
  obtain ⟨L, hL⟩ := (htheta.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    hctheta.deriv.norm
  have htm : AEStronglyMeasurable (fun y : α × ℝ => theta y.2) (μ.prod ν) :=
    (htheta.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hdtm : AEStronglyMeasurable (fun y : α × ℝ => deriv theta y.2) (μ.prod ν) :=
    ((htheta.continuous_deriv (by simp)).measurable.comp measurable_snd).aestronglyMeasurable
  have htb : ∀ᵐ y ∂μ.prod ν, ‖theta y.2‖ ≤ K := ae_of_all _ (fun y => hK (mem_range_self y.2))
  have hdtb : ∀ᵐ y ∂μ.prod ν, ‖deriv theta y.2‖ ≤ L := ae_of_all _ (fun y => hL (mem_range_self y.2))
  have heterm : Integrable (fun y => -(e y / den) * deriv theta y.2) (μ.prod ν) :=
    ((he.div_const den).neg).mul_bdd hdtm hdtb
  have hbase : Integrable (fun y => A*g y-B*r y-C*s y) (μ.prod ν) :=
    ((hg.const_mul A).sub (hr.const_mul B)).sub (hs.const_mul C)
  have hrest : Integrable (fun y => theta y.2 * (A*g y-B*r y-C*s y)) (μ.prod ν) :=
    hbase.bdd_mul htm htb
  have htotal : Integrable (fun y => -(e y / den) * deriv theta y.2 +
      theta y.2 * (A*g y-B*r y-C*s y)) (μ.prod ν) := heterm.add hrest
  refine ⟨htotal, ?_⟩
  have hinner : (fun t => ∫ x, -(e (x,t) / den) * deriv theta t +
      theta t * (A*g (x,t)-B*r (x,t)-C*s (x,t)) ∂μ) =ᵐ[ν]
      fun t => -((∫ x, e (x,t) ∂μ) / den) * deriv theta t +
        theta t * (A*(∫ x, g (x,t) ∂μ)-B*(∫ x, r (x,t) ∂μ)-C*(∫ x, s (x,t) ∂μ)) := by
    filter_upwards [he.prod_left_ae, hg.prod_left_ae, hr.prod_left_ae, hs.prod_left_ae]
      with t het hgt hrt hst
    have hAg : Integrable (fun x => A*g (x,t)) μ := hgt.const_mul A
    have hBr : Integrable (fun x => B*r (x,t)) μ := hrt.const_mul B
    have hCs : Integrable (fun x => C*s (x,t)) μ := hst.const_mul C
    have hAgBr : Integrable (fun x => A*g (x,t)-B*r (x,t)) μ := hAg.sub hBr
    have hbaseT : Integrable (fun x => A*g (x,t)-B*r (x,t)-C*s (x,t)) μ := hAgBr.sub hCs
    have het1 : Integrable (fun x => -(e (x,t) / den) * deriv theta t) μ :=
      ((het.div_const den).neg).mul_const (deriv theta t)
    have hrest1 : Integrable (fun x => theta t * (A*g (x,t)-B*r (x,t)-C*s (x,t))) μ :=
      hbaseT.const_mul (theta t)
    rw [integral_add het1 hrest1,
      integral_mul_const, integral_neg, integral_div, integral_const_mul,
      integral_sub hAgBr hCs, integral_sub hAg hBr, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hEtime := ((he.integral_prod_right.div_const den).mul_bdd
    (htheta.continuous_deriv (by simp)).aestronglyMeasurable
    (ae_of_all ν (fun t => hL (mem_range_self t))))
  have hRtime : Integrable (fun t => theta t *
      (A*(∫ x, g (x,t) ∂μ)-B*(∫ x, r (x,t) ∂μ)-C*(∫ x, s (x,t) ∂μ))) ν :=
    ((((hg.integral_prod_right.const_mul A).sub
    (hr.integral_prod_right.const_mul B)).sub (hs.integral_prod_right.const_mul C)).bdd_mul
    htheta.continuous.aestronglyMeasurable (ae_of_all ν (fun t => hK (mem_range_self t))))
  have hEtimeNeg : Integrable (fun t => -((∫ x, e (x,t) ∂μ) / den) * deriv theta t) ν := by
    exact hEtime.neg.congr (ae_of_all ν (fun t => (neg_mul _ _).symm))
  rw [integral_prod_symm _ htotal, integral_congr_ae hinner,
    integral_add hEtimeNeg hRtime]
  have hneg : (∫ t, -((∫ x, e (x,t) ∂μ) / den) * deriv theta t ∂ν) =
      -(∫ t, ((∫ x, e (x,t) ∂μ) / den) * deriv theta t ∂ν) := by
    simp only [neg_mul, integral_neg]
  rw [hneg]
  ring

end Wiener.LocalEnergy.Power
