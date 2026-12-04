/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeIntegral
public import PParabolic.Regularity.Degenerate.ReplacementFlux.MassMoment
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.Necessity
open Evolution

/-- The actual spatial mass and actual smoothing height give a quantitative
weighted moment on the original product measure. All moment integrability and
Fubini hypotheses are derived; no moment estimate or convergence is supplied. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.weighted_product_moment_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {b T : ℝ} (hbt : b < T)
    (v : α × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hv : AEStronglyMeasurable v (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => v (x,t)) μ)
    (C S q a d r : ℝ) (hC : 0 ≤ C) (hS : 0 < S) (hr : 1 < r)
    (hn : ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), 0 ≤ v y)
    (hh : ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), v y ≤ C*(y.2.val-b)^(-a)*S^d)
    (hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (∫ x, v (x,t) ∂μ) ≤ S)
    (he : 0 < 1+q-a*(r-1)) :
    Integrable (fun y => (y.2.val-b)^q*(v y)^r) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∫ y, (y.2.val-b)^q*(v y)^r ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
        (C^(r-1)*S^(1+d*(r-1)))*((T-b)^(1+q-a*(r-1))/(1+q-a*(r-1))) := by
  let F : α × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => (y.2.val-b)^q*(v y)^r
  let K := C^(r-1)*S^(1+d*(r-1))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hS.le _)
  have htc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (t.val-b)^q) :=
    (continuous_subtype_val.sub continuous_const).rpow_const (fun t => Or.inl (sub_pos.mpr t.property.1).ne')
  have hFm : AEStronglyMeasurable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    (htc.aestronglyMeasurable.comp_snd).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp_aestronglyMeasurable hv)
  have hsn := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hn
  have hsh := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hh
  have hslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => F (x,t)) μ ∧
      0 ≤ (∫ x, F (x,t) ∂μ) ∧ (∫ x, F (x,t) ∂μ) ≤ K*(t.val-b)^(q-a*(r-1)) := by
    filter_upwards [hi,hsn,hsh,hm] with t hit hnt hht hmt
    have ht : 0 < t.val-b := sub_pos.mpr t.property.1
    have hb : 0 ≤ C*(t.val-b)^(-a)*S^d := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg hS.le _)
    obtain ⟨hpow,hbound⟩ := PParabolic.Regularity.Internal.Necessity.integral_power_le_mass_times_bound μ hit hb hr (hnt.and hht) hmt
    refine ⟨(show Integrable (fun x => (t.val-b)^q*(v (x,t))^r) μ from hpow.const_mul ((t.val-b)^q)),integral_nonneg_of_ae ?_,?_⟩
    · filter_upwards [hnt] with x hx
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hx _)
    · calc
        _ = (t.val-b)^q*(∫ x, (v (x,t))^r ∂μ) := integral_const_mul _ _
        _ ≤ (t.val-b)^q*((C*(t.val-b)^(-a)*S^d)^(r-1)*S) := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht.le _)
        _ = _ := by
          rw [← mul_assoc,PParabolic.Regularity.Internal.Necessity.weighted_height_monomial C S (t.val-b) q a d r hC hS ht]
  have htint := PParabolic.Regularity.Internal.Necessity.source_time_power_integral hbt he
  have htime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => K*(t.val-b)^(q-a*(r-1))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have heq : 1+q-a*(r-1)-1 = q-a*(r-1) := by ring
    simpa only [heq] using htint.1.const_mul K
  have hnorm : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, ‖F (x,t)‖ ∂μ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply htime.mono' hFm.norm.prod_swap.integral_prod_right'
    filter_upwards [hslice,hsn] with t ht hnt
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    have hnF : (∫ x, ‖F (x,t)‖ ∂μ) = ∫ x, F (x,t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hnt] with x hx
      exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr t.property.1.le) _) (Real.rpow_nonneg hx _))
    simp only [Prod.swap_prod_mk]
    rw [hnF]
    exact ht.2.2
  have hFi : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    (integrable_prod_iff' hFm).mpr ⟨hslice.mono fun _ h => h.1,hnorm⟩
  refine ⟨hFi,?_⟩
  rw [integral_prod_symm _ hFi]
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, K*(t.val-b)^(q-a*(r-1)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_mono_ae hFi.integral_prod_right htime (hslice.mono fun _ h => h.2.2)
    _ = _ := by
      rw [integral_const_mul]
      have heq : q-a*(r-1) = (1+q-a*(r-1))-1 := by ring
      simp_rw [heq]
      rw [htint.2]
end Wiener.Necessity
