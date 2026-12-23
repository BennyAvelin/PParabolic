/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Capacity.CompactPotential

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The fraction of the prescribed obstacle height received at the origin. -/
def potentialWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ :=
  let d := CapacityDatum.ofBall (potentialTestData p Θ hΘ a ha j.val)
  compactPotential hn p hp ν Λ ν₁ A d
    (d.toReferenceCylinder.rayInclusion ⟨0, potential_origin_mem p Θ hΘ a ha j.val⟩) / a
-- END SIGNED COMMAND

end PParabolic.Coefficient
