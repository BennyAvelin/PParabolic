/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Uniform normalized gradient-energy quotient bounds for every finite p > 1. -/
module

public import PParabolic.Equation.Operator.Euler.GradientVariation
public import Mathlib.Analysis.Calculus.MeanValue
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-! The source quotient dominator and its actual Holder integrability. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- A dimension-independent constant for the normalized power quotient. -/
noncomputable def _root_.PParabolic.Equation.gradientQuotientConst (p : PParabolic.Exponent) : ℝ := (2 : ℝ) ^ (p.val - 1)

private theorem gradientQuotientConst_nonneg (p : PParabolic.Exponent) : 0 ≤ PParabolic.Equation.gradientQuotientConst p :=
  Real.rpow_nonneg (by norm_num) _

private theorem add_rpow_le_two_rpow_mul_add {a b r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hab : a + b ≤ 2 * max a b := by
    calc
      a + b ≤ max a b + max a b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := by ring
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) hab hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))
    _ = (2 : ℝ) ^ r * max (a ^ r) (b ^ r) := by rw [Real.rpow_max ha hb hr]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left
        (max_le_add_of_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
        (Real.rpow_nonneg (by norm_num) _)

private theorem gradient_derivative_le_source_dominator {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) {t : ℝ} (ht : |t| ≤ 1) :
    ‖inner ℝ (PParabolic.Equation.pFlux p (a + t • b)) b‖ ≤
      PParabolic.Equation.gradientQuotientConst p * (‖a‖ ^ (p.val - 1) + ‖b‖ ^ (p.val - 1)) * ‖b‖ := by
  have hn : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    calc
      ‖a + t • b‖ ≤ ‖a‖ + ‖t • b‖ := norm_add_le _ _
      _ = ‖a‖ + |t| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖a‖ + ‖b‖ := add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right ht (norm_nonneg b)).trans_eq (one_mul _))
  calc
    ‖inner ℝ (PParabolic.Equation.pFlux p (a + t • b)) b‖ ≤ ‖PParabolic.Equation.pFlux p (a + t • b)‖ * ‖b‖ :=
      norm_inner_le_norm _ _
    _ = ‖a + t • b‖ ^ (p.val - 1) * ‖b‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
    _ ≤ (‖a‖ + ‖b‖) ^ (p.val - 1) * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hn (sub_pos.mpr p.one_lt).le) (norm_nonneg b)
    _ ≤ PParabolic.Equation.gradientQuotientConst p * (‖a‖ ^ (p.val - 1) + ‖b‖ ^ (p.val - 1)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (add_rpow_le_two_rpow_mul_add (norm_nonneg a) (norm_nonneg b)
          (sub_pos.mpr p.one_lt).le) (norm_nonneg b)

/-- The actual normalized power difference quotient has the displayed source
bound, uniformly through both signs of the parameter and for all finite p > 1. -/
theorem _root_.PParabolic.Equation.Internal.gradient_energy_quotient_le {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1) :
    |((‖a + t • b‖ ^ p.val / p.val) - (‖a‖ ^ p.val / p.val)) / t| ≤
      PParabolic.Equation.gradientQuotientConst p * (‖a‖ ^ (p.val - 1) + ‖b‖ ^ (p.val - 1)) * ‖b‖ := by
  have hincrement := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => ‖a + s • b‖ ^ p.val / p.val)
    (f' := fun s : ℝ => inner ℝ (PParabolic.Equation.pFlux p (a + s • b)) b)
    (s := Set.Icc (-1 : ℝ) 1)
    (fun s _ => (PParabolic.Equation.Internal.hasDerivAt_gradient_energy p a b s).hasDerivWithinAt)
    (fun s hs => Wiener.gradient_derivative_le_source_dominator p a b (abs_le.mpr hs))
    (convex_Icc (-1 : ℝ) 1) (x := (0 : ℝ)) (y := t)
    (by norm_num) (abs_le.mp ht1)
  rw [abs_div, div_le_iff₀ ht0]
  simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hincrement

/-- The quotient constant is chosen before the dimension, vectors, and parameter;
its dependence is only on p. -/
private theorem exists_gradient_energy_quotient_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a b : PParabolic.HilbertVec n) (t : ℝ),
      0 < |t| → |t| ≤ 1 →
      |((‖a + t • b‖ ^ p.val / p.val) - (‖a‖ ^ p.val / p.val)) / t| ≤
        C * (‖a‖ ^ (p.val - 1) + ‖b‖ ^ (p.val - 1)) * ‖b‖ := by
  refine ⟨PParabolic.Equation.gradientQuotientConst p, gradientQuotientConst_nonneg p, ?_⟩
  intro n a b t ht0 ht1
  exact PParabolic.Equation.Internal.gradient_energy_quotient_le p a b ht0 ht1

/-- Holder proves integrability of exactly the displayed dominator from actual
Lp fields. The finite real multiplier is arbitrary and no finite-measure premise
is required. -/
theorem _root_.PParabolic.Equation.Internal.integrable_gradient_quotient_dominator
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (C : ℝ) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) :
    Integrable (fun x => C * (‖F x‖ ^ (p.val - 1) + ‖V x‖ ^ (p.val - 1)) * ‖V x‖) μ := by
  have hc : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hc.ennrealOfReal
  have hFp : MemLp (fun x => ‖F x‖ ^ (p.val - 1)) (ENNReal.ofReal p.conjugate) μ := by
    have h := (PParabolic.Equation.Internal.memLp_pFlux p hF).norm
    change MemLp (fun x => ‖PParabolic.Equation.pFlux p (F x)‖) (ENNReal.ofReal p.conjugate) μ at h
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using h
  have hVp : MemLp (fun x => ‖V x‖ ^ (p.val - 1)) (ENNReal.ofReal p.conjugate) μ := by
    have h := (PParabolic.Equation.Internal.memLp_pFlux p hV).norm
    change MemLp (fun x => ‖PParabolic.Equation.pFlux p (V x)‖) (ENNReal.ofReal p.conjugate) μ at h
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using h
  have hint := ((hFp.add hVp).integrable_mul hV.norm).const_mul C
  simpa only [Pi.mul_apply, Pi.add_apply, mul_assoc] using hint

/-- The pointwise bound specializes directly to the actual Euler gradient classes. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_energy_quotient_le {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (w v : PParabolic.FunctionSpaces.EnergySpace p D) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1)
    (x : PParabolic.Space n) :
    |((‖w.gradient x + t • v.gradient x‖ ^ p.val / p.val) -
        (‖w.gradient x‖ ^ p.val / p.val)) / t| ≤
      PParabolic.Equation.gradientQuotientConst p * (‖w.gradient x‖ ^ (p.val - 1) +
        ‖v.gradient x‖ ^ (p.val - 1)) * ‖v.gradient x‖ :=
  PParabolic.Equation.Internal.gradient_energy_quotient_le p (w.gradient x) (v.gradient x) ht0 ht1

/-- The source dominator is integrable for actual admissible Euler gradients. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.integrable_gradient_quotient_dominator {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (C : ℝ) (w v : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => C * (‖w.gradient x‖ ^ (p.val - 1) +
      ‖v.gradient x‖ ^ (p.val - 1)) * ‖v.gradient x‖) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.Equation.Internal.integrable_gradient_quotient_dominator p C (Lp.memLp w.gradient) (Lp.memLp v.gradient)

end Wiener
