/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
import PParabolic.Coefficient.Wiener.Assembly

public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- Theorem 1.3, prescribed-potential form. -/
theorem wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha) := by
  exact Internal.potential_assembly hn p hp ν Λ ν₁ A Θ hzero
-- END SIGNED COMMAND

end PParabolic.Coefficient
