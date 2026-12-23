/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingRadius
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingSliceData
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingUnionData

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The signed difference of the three capacities divided by height times receiving-ball volume. -/
def capacityDifferenceWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ :=
  let cap := fun d : PParabolic.CapacityDatum n =>
    parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall d)
  (cap (potentialTestData p Θ hΘ a ha j.val) + cap (Internal.receivingSliceData p Θ hΘ a ha j)
    - cap (Internal.receivingUnionData p Θ hΘ a ha j)) /
      (a * (volume (euclideanBall (n := n) (Internal.receivingRadius p j))).toReal)
-- END SIGNED COMMAND

end PParabolic.Coefficient
