/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener


/-! Uniform-bound interpolation for Lp functions. The estimate holds on an arbitrary
measure space and uses no conversion from a time Lp bound to time L2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α}

/-- A uniform norm bound gives the exact power estimate, including r = 1
and the zero vector. -/
private theorem norm_rpow_le_bound_mul_norm {x : E} {K r : ℝ}
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ K) :
    ‖x‖ ^ r ≤ K ^ (r - 1) * ‖x‖ := by
  calc
    ‖x‖ ^ r = ‖x‖ ^ ((r - 1) + 1) := by rw [sub_add_cancel]
    _ = ‖x‖ ^ (r - 1) * ‖x‖ :=
      Real.rpow_add_one' (norm_nonneg x) (by linarith only [hr])
    _ ≤ K ^ (r - 1) * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg x) hx (sub_nonneg.mpr hr)) (norm_nonneg x)

/-- Bounded norms with integrable first power have every real power at least
one integrable, even when the underlying measure is infinite. -/
theorem _root_.PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le {f : α → E} {K r : ℝ}
    (hr : 1 ≤ r) (hf : Integrable (fun x => ‖f x‖) μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => ‖f x‖ ^ r) μ := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ r) μ :=
    ((continuous_id : Continuous (fun y : ℝ => y)).rpow_const
      (fun _ => Or.inr (zero_le_one.trans hr))).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
  apply (hf.const_mul (K ^ (r - 1))).mono' hm
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Wiener.norm_rpow_le_bound_mul_norm hr hx

/-- The exact interpolation estimate under a shared essential norm bound. -/
theorem _root_.PParabolic.Analysis.Internal.integral_norm_rpow_le_bound_mul_integral_norm {f : α → E} {K r : ℝ}
    (hr : 1 ≤ r) (hf : Integrable (fun x => ‖f x‖) μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    (∫ x, ‖f x‖ ^ r ∂μ) ≤ K ^ (r - 1) * ∫ x, ‖f x‖ ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le hr hf hbound)
    (hf.const_mul (K ^ (r - 1)))
  exact hbound.mono fun _ hx => Wiener.norm_rpow_le_bound_mul_norm hr hx

/-- A shared essential norm bound upgrades convergence of the first-power
integral to convergence of every finite real power at least one. The index
filter and measure are arbitrary. -/
private theorem tendsto_integral_norm_rpow_zero_of_uniform_bound
    {ι : Type*} {l : Filter ι} {f : ι → α → E} {K r : ℝ}
    (hr : 1 ≤ r) (hf : ∀ i, Integrable (fun x => ‖f i x‖) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ K)
    (hlim : Tendsto (fun i => ∫ x, ‖f i x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖f i x‖ ^ r ∂μ) l (𝓝 0) := by
  have hupper : Tendsto (fun i => K ^ (r - 1) * ∫ x, ‖f i x‖ ∂μ) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (K ^ (r - 1))
  exact squeeze_zero
    (fun _ => integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => PParabolic.Analysis.Internal.integral_norm_rpow_le_bound_mul_integral_norm hr (hf i) (hbound i)) hupper

/-- The same uniform-bound upgrade expressed in the actual Lr seminorm.
There is no finite-measure or countability requirement. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound
    {ι : Type*} {l : Filter ι} {f : ι → α → E} {K r : ℝ}
    (hr : 1 ≤ r) (hf : ∀ i, Integrable (f i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ K)
    (hlim : Tendsto (fun i => ∫ x, ‖f i x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal r) μ) l (𝓝 0) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hq0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hrpos).ne'
  have hqtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hM (i : ι) : MemLp (f i) (ENNReal.ofReal r) μ := by
    apply (integrable_norm_rpow_iff (hf i).aestronglyMeasurable hq0 hqtop).mp
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le hr (hf i).norm (hbound i)
  have heq (i : ι) : eLpNorm (f i) (ENNReal.ofReal r) μ =
      ENNReal.ofReal ((∫ x, ‖f i x‖ ^ r ∂μ) ^ r⁻¹) := by
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      MemLp.eLpNorm_eq_integral_rpow_norm hq0 hqtop (hM i)
  simp_rw [heq]
  have hmoment := Wiener.tendsto_integral_norm_rpow_zero_of_uniform_bound hr
    (fun i => (hf i).norm) hbound hlim
  have hroot := hmoment.rpow_const (Or.inr (inv_pos.mpr hrpos).le)
  simpa only [Real.zero_rpow (inv_pos.mpr hrpos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal hroot

end Wiener
