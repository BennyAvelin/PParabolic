/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximationReal

/-! Proof module for
`PParabolic.FunctionSpaces.DirichletSpace.exists_initial_euler_approximation_pos`. -/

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
local notation "H" => ValueLp D

namespace PParabolic.Internal.TierA

/-- In dimension at least two, on a bounded open base and for p > 2*n/(n+2), choose one family of
Dirichlet initial approximations for all positive Euler mesh sizes, converging in L² as the step
tends to zero with vanishing step-weighted Dirichlet energy. -/
theorem exists_initial_euler_approximation_pos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (q0 : H) :
    ∃ w : ℝ → V,
      Tendsto (fun h => toValueLp hp (w h)) (𝓝[>] (0 : ℝ)) (𝓝 q0) ∧
      Tendsto (fun h => h * ‖w h‖ ^ p.val) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h → ‖toValueLp hp (w h)‖ ≤ ‖q0‖ + 1 := by
  exact PParabolic.FunctionSpaces.Evolution.exists_initial_recovery_family_of_step_size hn p ho hb hp q0

end PParabolic.Internal.TierA

end
