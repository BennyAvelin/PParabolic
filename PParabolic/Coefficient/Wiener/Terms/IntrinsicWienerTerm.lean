/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The supremum of zero and the increments passing the strict intrinsic mass test. -/
def intrinsicWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (_hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ :=
  sSup ({q : ℝ | ∃ (hq : 0 < q) (hqa : q ≤ a),
    Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ hΘ L hL a ha j q hq hqa))}
    ∪ {0})
-- END SIGNED COMMAND

end PParabolic.Coefficient
