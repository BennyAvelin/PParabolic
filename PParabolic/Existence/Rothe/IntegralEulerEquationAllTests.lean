-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.Existence.Rothe.IntegralEulerEquationAllTests.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace
open PParabolic.FunctionSpaces.Internal.Evolution
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V
local notation "H" => ValueLp D

namespace PParabolic.Existence.Rothe

/-- Source (manuscript, `supp:lem:cell-testing`). -/
theorem integral_euler_equation_all_tests
    {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (d : Fin N → Vstar)
    (J : Fin N → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (R : Fin N → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ k v, d k v + (∫ x, inner ℝ (J k x) (v.gradientLp x) ∂spatialMeasure D) =
      ∫ x, R k x * v.scalarLp x ∂spatialMeasure D) :
    ∀ v : Lp V p.q (timeMeasure b T),
      let ds := uniformStepProfile hbt hN d
      let Js := uniformStepProfile hbt hN J
      let Rs := uniformStepProfile hbt hN R
      Integrable (fun t => ds t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, Rs t x * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, ds t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, Rs t x * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.integral_euler_equation_all_tests (hn := hn) (p := p) (ho := ho) (hb := hb) (hbt := hbt) (hN := hN) (d := d) (J := J) (R := R) (heq := heq)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Existence.Rothe
-- FROZEN_ANCHOR_SUFFIX_END
