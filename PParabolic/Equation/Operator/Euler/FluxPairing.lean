/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Adaptation: work directly in the local Euclidean Hilbert carrier and use
Mathlib's norm-power Lp and Hölder APIs. License: 
-/
module

public import PParabolic.Equation.Operator.Euler.Equation
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
namespace Wiener
end Wiener


/-! The p-flux has the conjugate integrability needed by the weak Euler equation. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- Exact flux growth, including the singular range and the zero vector. -/
theorem _root_.PParabolic.Equation.Internal.norm_pFlux {n : ℕ} (p : PParabolic.Exponent) (z : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p z‖ = ‖z‖ ^ (p.val - 1) := by
  by_cases hz : z = 0
  · simp only [hz, PParabolic.Equation.Internal.pFlux_zero, norm_zero,
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [PParabolic.Equation.pFlux, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    ‖z‖ ^ (p.val - 2) * ‖z‖ = ‖z‖ ^ ((p.val - 2) + 1) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    _ = _ := by congr 1; ring

/-- Continuity at zero uses the positive exponent p-1, not p-2. -/
theorem _root_.PParabolic.Equation.Internal.continuous_pFlux {n : ℕ} (p : PParabolic.Exponent) : Continuous (PParabolic.Equation.pFlux (n := n) p) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, PParabolic.Equation.Internal.pFlux_zero]
    apply squeeze_zero_norm (fun x => (PParabolic.Equation.Internal.norm_pFlux p x).le)
    have h := ((Real.continuous_rpow_const (sub_pos.mpr p.one_lt).le).comp
      continuous_norm).tendsto (0 : PParabolic.HilbertVec n)
    simpa only [Function.comp_def, norm_zero,
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne'] using h
  · exact ((Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr hz))).comp
      continuous_norm.continuousAt).smul continuousAt_id

/-- An actual Lp gradient produces a flux in its Hölder-conjugate space. -/
theorem _root_.PParabolic.Equation.Internal.memLp_pFlux {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F : α → PParabolic.HilbertVec n} (hF : MemLp F p.q μ) :
    MemLp (fun x => PParabolic.Equation.pFlux p (F x)) (ENNReal.ofReal p.conjugate) μ := by
  have hr : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hp := hF.norm_rpow_div (q := ENNReal.ofReal (p.val - 1))
    (Or.inr (ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hp
  have he : p.q / ENNReal.ofReal (p.val - 1) = ENNReal.ofReal p.conjugate := by
    exact (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hp
  refine hp.congr_norm ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hF.aestronglyMeasurable) ?_
  exact ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), PParabolic.Equation.Internal.norm_pFlux]

/-- Hölder produces the gradient pairing; it is not assumed in the equation. -/
theorem _root_.PParabolic.Equation.Internal.integrable_pFlux_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F G : α → PParabolic.HilbertVec n} (hF : MemLp F p.q μ)
    (hG : MemLp G p.q μ) : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x)) μ := by
  have hc : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hc.ennrealOfReal
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hF
  have hint := hflux.norm.integrable_mul hG.norm
  exact hint.mono' (hflux.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (ae_of_all μ fun x => norm_inner_le_norm _ _)

end Wiener
