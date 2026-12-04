/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.UniformBoundInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
namespace Wiener
end Wiener


/-! The squared H-gap estimate implies convergence of the first-power time
integral on the finite source interval. These generic finite-measure estimates
are valid for arbitrary normed targets and index filters.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} [IsFiniteMeasure μ]

/-- The exact finite-measure Cauchy--Schwarz estimate for the first norm moment. -/
theorem _root_.PParabolic.Analysis.Internal.integral_norm_le_measure_rpow_mul_integral_sq_rpow
    {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ μ.real Set.univ ^ (1 / 2 : ℝ) *
      (∫ x, ‖f x‖ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hnorm : MemLp (fun x => ‖f x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [htwo] using hf.norm
  have hconst : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const 1
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun _ : α => (zero_le_one : (0 : ℝ) ≤ 1)) hnorm hconst
  simpa only [mul_one, Real.one_rpow, integral_const, smul_eq_mul,
    Real.rpow_two, one_pow, one_mul, mul_comm] using hh

/-- Vanishing squared norm integrals imply vanishing first norm integrals.
No convergence or pointwise boundedness of the functions is assumed. -/
private theorem tendsto_integral_norm_zero_of_integral_sq_zero
    {ι : Type*} {l : Filter ι} {f : ι → α → E}
    (hf : ∀ i, MemLp (f i) 2 μ)
    (hsq : Tendsto (fun i => ∫ x, ‖f i x‖ ^ (2 : ℕ) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖f i x‖ ∂μ) l (𝓝 0) := by
  have hroot := hsq.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hupper : Tendsto
      (fun i => μ.real Set.univ ^ (1 / 2 : ℝ) *
        (∫ x, ‖f i x‖ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using
      hroot.const_mul (μ.real Set.univ ^ (1 / 2 : ℝ))
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i => PParabolic.Analysis.Internal.integral_norm_le_measure_rpow_mul_integral_sq_rpow (hf i)) hupper

/-- Under one common essential bound, a vanishing squared norm moment gives
convergence in every finite Lr seminorm, including r below two. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_integral_sq_zero_of_uniform_bound
    {ι : Type*} {l : Filter ι} {f : ι → α → E} {K r : ℝ}
    (hr : 1 ≤ r) (hf : ∀ i, MemLp (f i) 2 μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ K)
    (hsq : Tendsto (fun i => ∫ x, ‖f i x‖ ^ (2 : ℕ) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal r) μ) l (𝓝 0) :=
  PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound hr (fun i => (hf i).integrable (by norm_num))
    hbound (Wiener.tendsto_integral_norm_zero_of_integral_sq_zero hf hsq)

end Wiener
