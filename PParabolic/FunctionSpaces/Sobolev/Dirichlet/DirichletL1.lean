/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! The source Dirichlet gradient norm controls the actual scalar L1 value.
The constant uses scalar Lp Poincare and finite volume, without an L2 bound. -/
public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Actual scalar values are integrable, for every finite exponent p > 1. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_scalarLp (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (v.scalarLp : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (Lp.memLp v.scalarLp).integrable (show 1 ≤ p.q from Fact.out)

/-- The L² value has the same L¹ integral as the original scalar representative. -/
private theorem integral_abs_toValueLp_eq_scalarLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, |v.scalarLp x| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  apply integral_congr_ae
  exact (v.toValueLp_ae hp).fun_comp abs

/-- Integrability is preserved by the actual L2 representative. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_toValueLp
    (hp : PParabolic.IsEnergyExponent n p)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  v.integrable_scalarLp.congr (v.toValueLp_ae hp).symm

/-- A domain/exponent constant is chosen before all scalar values and before hp. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_scalarLp_le (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |v.scalarLp x| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C₁ * ‖v‖ := by
  let : NeZero n := ⟨by omega⟩
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p ho hb
  let a : ℝ≥0∞ := (PParabolic.FunctionSpaces.spatialMeasure D Set.univ) ^ (1 - 1 / p.val)
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr ((div_le_one p.pos).mpr p.one_lt.le)) (measure_ne_top _ _)
  refine ⟨a.toReal * C, mul_nonneg ENNReal.toReal_nonneg hC, ?_⟩
  intro v
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ p.q from Fact.out) (Lp.aestronglyMeasurable v.scalarLp)
  simp only [ENNReal.toReal_one, div_one, PParabolic.Exponent.q_toReal] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp v.scalarLp).eLpNorm_ne_top ha) h
  rw [ENNReal.toReal_mul] at ht
  calc
    (∫ x, |v.scalarLp x| ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (eLpNorm (v.scalarLp : PParabolic.Space n → ℝ) 1 (PParabolic.FunctionSpaces.spatialMeasure D)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v.scalarLp), ← integral_norm_eq_lintegral_enorm
        (Lp.aestronglyMeasurable v.scalarLp)]
      rfl
    _ ≤ ‖v.scalarLp‖ * a.toReal := ht
    _ ≤ (C * ‖v‖) * a.toReal :=
      mul_le_mul_of_nonneg_right (hP v.toClass) ENNReal.toReal_nonneg
    _ = (a.toReal * C) * ‖v‖ := by ring

/-- The source V-to-L1 estimate for the actual H value, with constant before hp. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_toValueLp_le (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (hp : PParabolic.IsEnergyExponent n p) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C₁ * ‖v‖ := by
  obtain ⟨C₁, hC₁, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_scalarLp_le hn p ho hb
  refine ⟨C₁, hC₁, fun hp v => ?_⟩
  rw [(Wiener.DirichletSpace.integral_abs_toValueLp_eq_scalarLp (v := v) hp)]
  exact hbound v

end Wiener.DirichletSpace
