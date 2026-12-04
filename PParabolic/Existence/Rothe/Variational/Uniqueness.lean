/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Existence.Rothe.Variational.PairingIntegrability
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.SatisfiesEulerEquation
end Wiener.SatisfiesEulerEquation


/-! Difference testing and uniqueness for the literal Euler equation.
-/

public section

open MeasureTheory
open scoped Topology

namespace Wiener

/-- Subtracting two actual Euler equations and testing with their literal graph
 difference gives the squared L2 value distance and both difference pairings. -/
private theorem SatisfiesEulerEquation.difference_identity
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D}
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.FunctionSpaces.EnergySpace p D} (hu : PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f u)
    (hv : PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f v) :
    h⁻¹ * ‖u.value - v.value‖ ^ 2 +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradient x) - PParabolic.Equation.pFlux p (v.gradient x))
        (u.gradient x - v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (f x (u.value x) - f x (v.value x)) * (u.value x - v.value x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let z := PParabolic.FunctionSpaces.EnergySpace.sub hDopen u v
  have hzu : (z.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.value x - v.value x := Lp.coeFn_sub u.value v.value
  have hzg : (z.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.gradient x - v.gradient x := Lp.coeFn_sub u.gradient v.gradient
  have hvalue : inner ℝ (u.value - q) z.value - inner ℝ (v.value - q) z.value =
      ‖u.value - v.value‖ ^ 2 := by
    rw [← inner_sub_left]
    have hd : (u.value - q) - (v.value - q) = u.value - v.value := by abel
    rw [hd]
    exact real_inner_self_eq_norm_sq _
  have hflux :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradient x)) (z.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (v.gradient x)) (z.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradient x) - PParabolic.Equation.pFlux p (v.gradient x))
        (u.gradient x - v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub (PParabolic.Existence.Internal.integrable_euler_flux_pairing u z) (PParabolic.Existence.Internal.integrable_euler_flux_pairing v z)]
    apply integral_congr_ae
    filter_upwards [hzg] with x hx
    rw [← inner_sub_left, hx]
  have hreaction :
      (∫ x, f x (u.value x) * z.value x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, f x (v.value x) * z.value x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (f x (u.value x) - f x (v.value x)) * (u.value x - v.value x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub (PParabolic.Existence.Internal.integrable_euler_reaction_pairing hDbounded hf u z)
      (PParabolic.Existence.Internal.integrable_euler_reaction_pairing hDbounded hf v z)]
    apply integral_congr_ae
    filter_upwards [hzu] with x hx
    rw [← sub_mul, hx]
  have hid := congrArg₂ (fun a b : ℝ => a - b) (hu z) (hv z)
  rw [← hvalue, ← hflux, ← hreaction]
  linarith only [hid]

/-- The actual flux difference pairing is nonnegative for every pair of fields. -/
private theorem integral_pFlux_difference_nonneg
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradient x) - PParabolic.Equation.pFlux p (v.gradient x))
      (u.gradient x - v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
  integral_nonneg (fun x => PParabolic.Equation.Internal.pFlux_monotone p (u.gradient x) (v.gradient x))

/-- The reaction difference pairing has the source antimonotonicity sign. -/
private theorem IsBoundedNonincreasingReaction.integral_difference_nonpos
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {M : ℝ}
    {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (∫ x, (f x (u.value x) - f x (v.value x)) * (u.value x - v.value x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [hf.2] with x hx
  rcases le_total (u.value x) (v.value x) with hle | hle
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.2 hle)) (sub_nonpos.mpr hle)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.2 hle)) (sub_nonneg.mpr hle)

/-- Positive time step, bounded reaction antimonotonicity, and actual flux
 monotonicity give uniqueness of the Euler graph element for arbitrary previous L2 data. -/
theorem _root_.PParabolic.Equation.Internal.SatisfiesEulerEquation.unique
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) {q : PParabolic.FunctionSpaces.ValueLp D}
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.FunctionSpaces.EnergySpace p D} (hu : PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f u)
    (hv : PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f v) : u = v := by
  have hid := (Wiener.SatisfiesEulerEquation.difference_identity (hu := hu) hDopen hDbounded hf hv)
  have hflux := Wiener.integral_pFlux_difference_nonneg u v
  have hreaction := (Wiener.IsBoundedNonincreasingReaction.integral_difference_nonpos (hf := hf) u v)
  have hnorm : h⁻¹ * ‖u.value - v.value‖ ^ 2 ≤ 0 := by
    linarith only [hid, hflux, hreaction]
  have hsq : ‖u.value - v.value‖ ^ 2 ≤ 0 :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr hh)).mp
      (by simpa only [mul_zero] using hnorm)
  have hz : ‖u.value - v.value‖ = 0 :=
    (sq_eq_zero_iff).mp (le_antisymm hsq (sq_nonneg _))
  apply PParabolic.FunctionSpaces.EnergySpace.value_injective hDopen
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end Wiener
