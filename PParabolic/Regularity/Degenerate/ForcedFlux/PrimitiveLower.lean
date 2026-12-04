/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.ClippedPrimitive
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity

/-- The literal clipped primitive approximates k*s from below with a
uniform quadratic error, including negative and zero scalar values. -/
private theorem clipped_scalar_primitive_lower (k s : ℝ) :
    k*s-k^2/2 ≤ (1/2:ℝ)*s^2-(1/2:ℝ)*(max (s-k) 0)^2 := by
  by_cases h : s ≤ k
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [sq_nonneg (s-k)]
  · rw [max_eq_left (by linarith : 0 ≤ s-k)]
    nlinarith only []

/-- Actual L2 membership and the actual constant threshold identify the
clipped H primitive with its scalar integral. The lower approximation error
is integrated against the genuine finite spatial measure. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (u c : Lp ℝ 2 μ) (k : ℝ)
    (hc : (c : α → ℝ) =ᵐ[μ] fun _ => k) :
    k*(∫ x, u x ∂μ)-(k^2/2)*μ.real Set.univ ≤
      (1/2:ℝ)*‖u‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy u c := by
  have hsq : Integrable (fun x => (u x)^2) μ := (Lp.memLp u).integrable_sq
  have hpsq : Integrable (fun x => (Lp.posPart (u-c) x)^2) μ := (Lp.memLp (Lp.posPart (u-c))).integrable_sq
  have hiu : Integrable (fun x => u x) μ := (Lp.memLp u).integrable (by norm_num)
  have hnorm : (1/2:ℝ)*‖u‖^2 = ∫ x, (1/2:ℝ)*(u x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
    congr 1
    funext x
    simp
  rw [hnorm,PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral,← integral_sub (hsq.const_mul _) (hpsq.const_mul _)]
  have hl : Integrable (fun x => k*u x-k^2/2) μ := (hiu.const_mul k).sub (integrable_const _)
  have he : k*(∫ x, u x ∂μ)-(k^2/2)*μ.real Set.univ = ∫ x, k*u x-k^2/2 ∂μ := by
    rw [integral_sub (hiu.const_mul k) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
    ring
  rw [he]
  apply integral_mono_ae hl ((hsq.const_mul _).sub (hpsq.const_mul _))
  filter_upwards [hc,Lp.coeFn_posPart (u-c),Lp.coeFn_sub u c] with x hcx hpx hsub
  change k*u x-k^2/2 ≤ (1/2:ℝ)*(u x)^2-(1/2:ℝ)*(Lp.posPart (u-c) x)^2
  rw [hpx,hsub,Pi.sub_apply,hcx]
  exact Wiener.Necessity.clipped_scalar_primitive_lower k (u x)
end Wiener.Necessity
