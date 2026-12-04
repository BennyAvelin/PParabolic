/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Exact initial cutoff mass and zero initial annular energy from supported data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- An annular spatial test outside the original support has zero initial
weighted square energy, directly from the original support condition. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_initial_energy_zero
    {n : ℕ} (p : PParabolic.Exponent) {R : ℝ} (hR : 0 < R)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
    (hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    {η : PParabolic.Space n → ℝ}
    (hsη : tsupport η ⊆ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2}) :
    (∫ x, (u0 x)^2 * η x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hsupport] with x hx
  change (u0 x)^2 * η x ^ p.val = 0
  by_cases hη : η x = 0
  · rw [hη,Real.zero_rpow p.pos.ne',mul_zero]
  · have hann := hsη (subset_tsupport η hη)
    have hout : x ∉ PParabolic.euclideanBall R := by
      intro hxin
      change PParabolic.spatialLength x < R at hxin
      linarith only [hann.1,hxin,hR]
    rw [hx hout,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul]

/-- The chosen source cutoff records exactly the original initial mass. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_initial_cutoff_integral
    {n : ℕ} {R : ℝ} (hR : 0 < R)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
    (hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    {χ : PParabolic.Space n → ℝ}
    (hχ1 : ∀ x, PParabolic.spatialLength x ≤ 7*R/2 → χ x = 1) :
    (∫ x, u0 x * χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
      ∫ x in PParabolic.euclideanBall R, u0 x := by
  have heq : (fun x => u0 x * χ x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
      (PParabolic.euclideanBall R).indicator (u0 : PParabolic.Space n → ℝ) := by
    filter_upwards [hsupport] with x hx
    by_cases hxin : x ∈ PParabolic.euclideanBall R
    · have hsmall : PParabolic.spatialLength x ≤ 7*R/2 := by
        change PParabolic.spatialLength x < R at hxin
        linarith only [hxin,hR]
      rw [hχ1 x hsmall,mul_one,indicator_of_mem hxin]
    · rw [hx hxin,zero_mul,indicator_of_notMem hxin]
  rw [integral_congr_ae heq,integral_indicator (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet]
  have hsub : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    have hh : PParabolic.spatialLength x < R := hx
    linarith only [hh,hR]
  change (∫ x, u0 x ∂((volume.restrict (PParabolic.euclideanBall (6*R))).restrict
    (PParabolic.euclideanBall R))) = _
  rw [Measure.restrict_restrict (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet,
    inter_eq_left.mpr hsub]

end Wiener.LocalEnergy.Singular
