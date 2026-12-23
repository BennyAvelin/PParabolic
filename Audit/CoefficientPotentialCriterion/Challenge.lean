/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm

/-! Comparator challenge declarations for CoefficientPotentialCriterion. -/

@[expose] public section

namespace PParabolic.Comparator.CoefficientPotentialCriterion
end PParabolic.Comparator.CoefficientPotentialCriterion

namespace PParabolic.Coefficient

section challenge_001

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open PParabolic.Coefficient

variable {n : ℕ}

set_option warn.sorry false in
theorem _root_.PParabolic.Comparator.CoefficientPotentialCriterion.wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha) := by sorry

end challenge_001

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientPotentialCriterion

end PParabolic.Comparator.CoefficientPotentialCriterion
