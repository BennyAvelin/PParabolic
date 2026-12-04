-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Existence.Rothe.Initialization.ExistsInitialEulerApproximationPos.Proof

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

namespace PParabolic.FunctionSpaces.DirichletSpace

/-- Source (manuscript, `supp:lem:initial-approximation`). -/
theorem exists_initial_euler_approximation_pos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (q0 : H) :
    ∃ w : ℝ → V,
      Tendsto (fun h => toValueLp hp (w h)) (𝓝[>] (0 : ℝ)) (𝓝 q0) ∧
      Tendsto (fun h => h * ‖w h‖ ^ p.val) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h → ‖toValueLp hp (w h)‖ ≤ ‖q0‖ + 1 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_initial_euler_approximation_pos ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.FunctionSpaces.DirichletSpace
-- FROZEN_ANCHOR_SUFFIX_END
