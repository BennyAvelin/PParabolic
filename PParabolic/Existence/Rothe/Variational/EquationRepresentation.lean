/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceCorrespondence
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener


/-! Equivalence of the class-valued and literal representative Euler equations. -/

@[expose] public section

open MeasureTheory

namespace Wiener

/-- The literal one-step Euler equation on genuine zero-trace Sobolev
representatives, with the previous value retained as its canonical `L²`
representative. -/
def _root_.PParabolic.Existence.Internal.SatisfiesRawEulerEquation {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
    h⁻¹ * (∫ x,
        (u.toW1pFunction.toFun x - (q : PParabolic.Space n → ℝ) x) * v.toW1pFunction.toFun x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
        (PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x (u.toW1pFunction.toFun x) * v.toW1pFunction.toFun x
        ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- For one solution and one test, the class-valued Euler identity is exactly
the literal representative identity whenever the four natural value and
gradient representative equalities hold. -/
theorem _root_.PParabolic.Existence.Internal.eulerEquation_fixedTest_iff_raw {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D} {f : PParabolic.Space n → ℝ → ℝ}
    {w v : PParabolic.FunctionSpaces.EnergySpace p D} {u z : PParabolic.FunctionSpaces.W10pFunction D p.q}
    (hwu : (w.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun)
    (hwg : (w.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))
    (hvz : (v.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun)
    (hvg : (v.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) :
    h⁻¹ * inner ℝ (w.value - q) v.value +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradient x)) (v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, f x (w.value x) * v.value x ∂PParabolic.FunctionSpaces.spatialMeasure D ↔
      h⁻¹ * (∫ x,
          (u.toW1pFunction.toFun x - (q : PParabolic.Space n → ℝ) x) * z.toW1pFunction.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
          (PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, f x (u.toW1pFunction.toFun x) * z.toW1pFunction.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hvalue : inner ℝ (w.value - q) v.value =
      ∫ x, (u.toW1pFunction.toFun x - (q : PParabolic.Space n → ℝ) x) *
        z.toW1pFunction.toFun x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub w.value q, hwu, hvz] with x hsub hu hz
    rw [hsub]
    simp only [Pi.sub_apply, hu, hz, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradient x)) (v.gradient x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
        (PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hwg, hvg] with x hu hz
    rw [hu, hz]
  have hreaction : (∫ x, f x (w.value x) * v.value x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x (u.toW1pFunction.toFun x) * z.toW1pFunction.toFun x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hwu, hvz] with x hu hz
    rw [hu, hz]
  rw [hvalue, hflux, hreaction]

/-- Under the stated domain and exponent hypotheses, the class equation for the
class of a zero-trace witness is equivalent to the equation against every
zero-trace Sobolev test. -/
theorem _root_.PParabolic.Existence.Internal.satisfiesEulerEquation_ofZeroTrace_iff {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f
        (PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp u) ↔
      PParabolic.Existence.Internal.SatisfiesRawEulerEquation p D h q f u := by
  let wu := PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp u
  have hwu := PParabolic.FunctionSpaces.EnergySpace.value_ofZeroTrace hn hDopen hDbounded p hp u
  have hwg := PParabolic.FunctionSpaces.EnergySpace.gradient_ofZeroTrace hn hDopen hDbounded p hp u
  constructor
  · intro hclass z
    let vz := PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp z
    have hvz := PParabolic.FunctionSpaces.EnergySpace.value_ofZeroTrace hn hDopen hDbounded p hp z
    have hvg := PParabolic.FunctionSpaces.EnergySpace.gradient_ofZeroTrace hn hDopen hDbounded p hp z
    exact (PParabolic.Existence.Internal.eulerEquation_fixedTest_iff_raw hwu hwg hvz hvg).mp (hclass vz)
  · intro hraw v
    obtain ⟨z, hvz, hvg⟩ := v.represents
    exact (PParabolic.Existence.Internal.eulerEquation_fixedTest_iff_raw hwu hwg hvz hvg).mpr (hraw z)

end Wiener
