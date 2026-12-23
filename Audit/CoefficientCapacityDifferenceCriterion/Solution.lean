/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionCapacityDifference
public import PParabolic.Coefficient.Wiener.Terms.CapacityDifferenceWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries

/-! Comparator solution declarations for CoefficientCapacityDifferenceCriterion. -/

@[expose] public section

namespace PParabolic.Comparator.CoefficientCapacityDifferenceCriterion
end PParabolic.Comparator.CoefficientCapacityDifferenceCriterion

namespace PParabolic.Coefficient

section solution_001

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientCapacityDifferenceCriterion.wienerCriterion_capacityDifference (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) ∧
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
          (1 / (k : ℝ)) (by positivity))) := by
  exact _root_.PParabolic.Coefficient.wienerCriterion_capacityDifference hn p hp ν Λ ν₁ A Θ hzero

end solution_001

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientCapacityDifferenceCriterion

end PParabolic.Comparator.CoefficientCapacityDifferenceCriterion
