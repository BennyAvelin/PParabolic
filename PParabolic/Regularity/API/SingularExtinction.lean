/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Regularity.Singular.Extinction

/-! Singular extinction estimates in the energy exponent range. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

noncomputable section

/-- A singular zero-Dirichlet solution vanishes after the quantitative extinction time. -/
theorem _root_.PParabolic.extinction_singular :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : PParabolic.IsEnergyExponent n p),
  0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 ∧
  ∀ (R a c T : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a) (hcT : c < T),
    let D := PParabolic.euclideanBall (n := n) (6 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
    ∀ u0 : PParabolic.FunctionSpaces.ValueLp D, ∀ u : PParabolic.FunctionSpaces.Evolution.HPath D c T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT u0 (fun _ _ _ => 0) u →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
        c + PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 * R ^ p.val * a ^ (2 - p.val) ≤ t.val →
        u t = 0 :=
  @PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.quantitative_singular_extinction
