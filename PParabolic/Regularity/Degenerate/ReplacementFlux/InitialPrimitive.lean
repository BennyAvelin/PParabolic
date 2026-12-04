/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.CutoffError
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RegularizedMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Wiener.Necessity

/-- Actual bounded state data control the retained lower-time primitive.
This bound permits the source's delta^gamma endpoint passage without imposing
zero initial values. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.bounded_shifted_initial_primitive {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {v chi : α → ℝ}
    (hv : AEStronglyMeasurable v μ) (hchi : AEStronglyMeasurable chi μ)
    {M beta eps : ℝ} (hM : 0 ≤ M) (hbeta : 0 < beta) (heps : 0 < eps)
    (hvr : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ M)
    (hcr : ∀ᵐ x ∂μ, 0 ≤ chi x ∧ chi x ≤ 1) :
    Integrable (fun x => chi x*((v x+eps)^(1+beta)/(1+beta))) μ ∧
      0 ≤ (∫ x, chi x*((v x+eps)^(1+beta)/(1+beta)) ∂μ) ∧
      (∫ x, chi x*((v x+eps)^(1+beta)/(1+beta)) ∂μ) ≤
        μ.real Set.univ * ((M+eps)^(1+beta)/(1+beta)) := by
  let B := (M+eps)^(1+beta)/(1+beta)
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hm : AEStronglyMeasurable (fun x => chi x*((v x+eps)^(1+beta)/(1+beta))) μ := by
    apply (hchi.mul ((PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv
      (hvr.mono fun _ h => h.1) heps (1+beta)).mul_const ((1+beta)⁻¹))).congr
    filter_upwards [] with x
    simp only [Pi.mul_apply,div_eq_mul_inv]
  have hr : ∀ᵐ x ∂μ, 0 ≤ chi x*((v x+eps)^(1+beta)/(1+beta)) ∧
      chi x*((v x+eps)^(1+beta)/(1+beta)) ≤ B := by
    filter_upwards [hvr,hcr] with x hx hc
    have h0 : 0 ≤ (v x+eps)^(1+beta)/(1+beta) :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
    refine ⟨mul_nonneg hc.1 h0,?_⟩
    exact (mul_le_of_le_one_left h0 hc.2).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by linarith))
  have hi : Integrable (fun x => chi x*((v x+eps)^(1+beta)/(1+beta))) μ :=
    (integrable_const B).mono' hm (hr.mono fun _ h => by simpa only [Real.norm_of_nonneg h.1] using h.2)
  refine ⟨hi,integral_nonneg_of_ae (hr.mono fun _ h => h.1),?_⟩
  simpa only [integral_const,smul_eq_mul] using integral_mono_ae hi (integrable_const B) (hr.mono fun _ h => h.2)

/-- A fixed original height bound makes the actual lower-time primitive
vanish after multiplication by the source's positive time power. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.tendsto_time_power_mul_bound (gamma B : ℝ) (hgamma : 0 < gamma) :
    Tendsto (fun delta : ℝ => delta^gamma*B) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuous_rpow_const hgamma.le).continuousAt (x := (0 : ℝ))
  simpa only [Real.zero_rpow hgamma.ne',zero_mul] using
    (hc.tendsto.mono_left nhdsWithin_le_nhds).mul_const B
end Wiener.Necessity
