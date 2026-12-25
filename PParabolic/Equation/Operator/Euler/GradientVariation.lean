/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Differentiation of the genuine Euclidean gradient energy. -/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Analysis.EuclideanMidpointIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener


/-! The local domination required for differentiation is produced from Lp data. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- Pointwise directional derivative of the normalized Euclidean power, including
zero vectors and the singular range between one and two. -/
theorem _root_.PParabolic.Equation.Internal.hasDerivAt_gradient_energy {n : ℕ} (p : PParabolic.Exponent)
    (F V : PParabolic.HilbertVec n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖F + s • V‖ ^ p.val / p.val)
      (inner ℝ (PParabolic.Equation.pFlux p (F + t • V)) V) t := by
  have hline : HasDerivAt (fun s : ℝ => F + s • V) V t := by
    simpa using ((hasDerivAt_id t).smul_const V).const_add F
  have h := ((hasFDerivAt_norm_rpow (F + t • V) p.one_lt).comp_hasDerivAt t hline).div_const p.val
  convert! h using 1
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    PParabolic.Equation.pFlux, inner_smul_left, RCLike.conj_to_real]
  field_simp [p.pos.ne']

private theorem integrable_gradient_derivative_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) :
    Integrable (fun x => (‖F x‖ + ‖V x‖) ^ (p.val - 1) * ‖V x‖) μ := by
  have hr : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hp := (hF.norm.add hV.norm).norm_rpow_div (q := ENNReal.ofReal (p.val - 1))
    (Or.inr (ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hp
  have he : p.q / ENNReal.ofReal (p.val - 1) = ENNReal.ofReal p.conjugate :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hp
  have hc : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hc.ennrealOfReal
  have hint := hp.integrable_mul hV.norm
  simpa only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    using! hint

private theorem gradient_derivative_le {n : ℕ} (p : PParabolic.Exponent)
    (F V : PParabolic.HilbertVec n) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    ‖inner ℝ (PParabolic.Equation.pFlux p (F + t • V)) V‖ ≤
      (‖F‖ + ‖V‖) ^ (p.val - 1) * ‖V‖ := by
  have hn : ‖F + t • V‖ ≤ ‖F‖ + ‖V‖ := by
    calc
      _ ≤ ‖F‖ + ‖t • V‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul]
        exact add_le_add_right
          ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)) _
  calc
    _ ≤ ‖PParabolic.Equation.pFlux p (F + t • V)‖ * ‖V‖ := norm_inner_le_norm _ _
    _ = ‖F + t • V‖ ^ (p.val - 1) * ‖V‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hn (sub_pos.mpr p.one_lt).le) (norm_nonneg _)

private theorem gradient_energy_aestronglyMeasurable
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) (t : ℝ) :
    AEStronglyMeasurable (fun x => ‖F x + t • V x‖ ^ p.val / p.val) μ := by
  have h := ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
    (hF.aestronglyMeasurable.add (hV.aestronglyMeasurable.const_smul t)).norm).mul_const p.val⁻¹
  exact h.congr (ae_of_all μ fun x => by
    simp only [div_eq_mul_inv, Pi.add_apply, Pi.smul_apply])

/-- Differentiation under the gradient-energy integral from actual Lp hypotheses.
The domination and the integrability of the derivative are consequences, not premises. -/
theorem _root_.PParabolic.Equation.Internal.hasDerivAt_integral_gradient_energy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖F x + t • V x‖ ^ p.val / p.val ∂μ)
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (V x) ∂μ) 0 := by
  let B : α → ℝ := fun x => (‖F x‖ + ‖V x‖) ^ (p.val - 1) * ‖V x‖
  have hmeas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun x => ‖F x + t • V x‖ ^ p.val / p.val) μ :=
    Eventually.of_forall (Wiener.gradient_energy_aestronglyMeasurable p hF hV)
  have hint : Integrable (fun x => ‖F x + (0 : ℝ) • V x‖ ^ p.val / p.val) μ := by
    simpa only [zero_smul, add_zero] using
      (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hF).div_const p.val
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖inner ℝ (PParabolic.Equation.pFlux p (F x + t • V x)) (V x)‖ ≤ B x := by
    exact ae_of_all μ fun x t ht => Wiener.gradient_derivative_le p (F x) (V x)
      (by exact (by simpa only [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < 1).le)
  have hdmeas : AEStronglyMeasurable
      (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x + (0 : ℝ) • V x)) (V x)) μ := by
    simpa only [zero_smul, add_zero] using
      ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hF.aestronglyMeasurable).inner hV.aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => ‖F x + s • V x‖ ^ p.val / p.val)
        (inner ℝ (PParabolic.Equation.pFlux p (F x + t • V x)) (V x)) t :=
    ae_of_all μ fun x t _ => PParabolic.Equation.Internal.hasDerivAt_gradient_energy p (F x) (V x) t
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => ‖F x + t • V x‖ ^ p.val / p.val)
    (F' := fun t x => inner ℝ (PParabolic.Equation.pFlux p (F x + t • V x)) (V x))
    (bound := B)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hmeas hint hdmeas hbound
    (Wiener.integrable_gradient_derivative_bound p hF hV) hdiff
  simpa only [zero_smul, add_zero] using hd.2

end Wiener
