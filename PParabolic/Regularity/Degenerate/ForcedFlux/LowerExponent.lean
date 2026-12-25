/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Spatial
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Lower-exponent convergence follows from actual finite measure and the
original strong convergence; no approximation convergence is supplied anew. -/
private theorem tendsto_eLpNorm_lower_exponent {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p r : PParabolic.Exponent) (hrp : r.val ≤ p.val)
    (f : ℕ → α → ℝ) (hm : ∀ j, AEStronglyMeasurable (f j) μ)
    (ht : Tendsto (fun j => eLpNorm (f j) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) r.q μ) atTop (𝓝 0) := by
  have hE : r.q ≤ p.q := ENNReal.ofReal_le_ofReal hrp
  let K := μ univ ^ (1/r.val-1/p.val)
  have he : 0 ≤ 1/r.val-1/p.val := sub_nonneg.mpr (one_div_le_one_div_of_le r.pos hrp)
  have hK : K ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg he (measure_ne_top μ univ)).ne
  have hlim : Tendsto (fun j => K*eLpNorm (f j) p.q μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := K) ht (Or.inr hK)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro j
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hE (hm j)
  simpa only [p.q_toReal,r.q_toReal,mul_comm] using H

/-- Actual zero trace survives lowering the exponent on the ORIGINAL finite
spatial domain, with the SAME values, gradients and smooth approximants. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_w10p_lower_exponent {n : ℕ} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) (p r : PParabolic.Exponent) (hrp : r.val ≤ p.val)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D r.q, v.toFun = u.toFun ∧ v.grad = u.grad := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hE : r.q ≤ p.q := ENNReal.ofReal_le_ofReal hrp
  refine ⟨{ toFun := u.toFun
            grad := u.grad
            memLp := u.memLp.mono_exponent hE
            gradMemLp := fun i => (u.gradMemLp i).mono_exponent hE
            hasWeakGradient := u.hasWeakGradient
            approx := u.approx
            approx_smooth := u.approx_smooth
            approx_hasCompactSupport := u.approx_hasCompactSupport
            approx_support_subset := u.approx_support_subset
            tendsto_approx := ?_
            tendsto_approx_grad := ?_ },rfl,rfl⟩
  · exact Wiener.Necessity.tendsto_eLpNorm_lower_exponent (volume.restrict D) p r hrp _
      (fun j => (u.approx_smooth j).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable) u.tendsto_approx
  · intro i
    exact Wiener.Necessity.tendsto_eLpNorm_lower_exponent (volume.restrict D) p r hrp _
      (fun j => (((u.approx_smooth j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub (u.gradMemLp i).aestronglyMeasurable)
      (u.tendsto_approx_grad i)
end Wiener.Necessity
