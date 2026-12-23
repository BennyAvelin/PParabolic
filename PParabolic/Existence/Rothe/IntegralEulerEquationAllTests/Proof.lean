/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
import PParabolic.Existence.Rothe.DiscreteEuler.CellPairing

/-! Proof module for `PParabolic.Existence.Rothe.integral_euler_equation_all_tests`. -/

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

namespace PParabolic.Internal.TierA

/-- In dimension at least two on a slab over a bounded open base, the finite Euler identities for
every spatial Dirichlet test give the exact integrated identity for every Bochner L^p test. -/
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
        ∫ t, ∫ x, Rs t x * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T := by
  exact PParabolic.Existence.Internal.Rothe.integral_euler_equation_of_cell_equations hn p ho hb hbt hN d J R heq

end PParabolic.Internal.TierA
