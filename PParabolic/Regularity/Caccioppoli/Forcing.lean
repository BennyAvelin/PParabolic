/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Source-free support cancellation, retaining the original common all-test time quantifier. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
  {hb : Bornology.IsBounded D} {hn : 2 ≤ n} {b T : ℝ}

/-- Vanishing forcing on the nonzero cutoff product suffices; forcing outside
that support is unrestricted. This is an internal consumer for the produced test. -/
private theorem ae_weighted_forcing_work_zero
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      χ y.1 * θ y.2.val ≠ 0 → f y = 0)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (G t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => χ x ^ p.val * u.interior t x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      θ t.val ^ p.val *
        (∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (G t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hsource, hshare] with t hs ht
  rw [← integral_const_mul]
  apply integral_eq_zero_of_ae
  filter_upwards [hs, ht] with x hfx hGx
  change θ t.val ^ p.val * (f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (G t)) hp x)) = 0
  rw [hGx]
  by_cases hθ : θ t.val = 0
  · rw [hθ, Real.zero_rpow p.pos.ne', zero_mul]
  by_cases hχ : χ x = 0
  · rw [hχ, Real.zero_rpow p.pos.ne', zero_mul, mul_zero, mul_zero]
  rw [hfx (mul_ne_zero hχ hθ), zero_mul, mul_zero]

/-- Select the actual time-dependent test only after the original PDE and
support condition have been restricted to their common full-measure time set. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_localized_equation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      χ y.1 * θ y.2.val ≠ 0 → f y = 0)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (G t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => χ x ^ p.val * u.interior t x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      θ t.val ^ p.val * d t (G t) + θ t.val ^ p.val *
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((G t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
  filter_upwards [heq, Wiener.LocalEnergy.Caccioppoli.ae_weighted_forcing_work_zero hp χ θ hsource hshare]
    with t ht hforce
  have h := congrArg (fun r : ℝ => θ t.val ^ p.val * r) (ht (G t))
  rw [mul_add, hforce] at h
  exact h

end Wiener.LocalEnergy.Caccioppoli
