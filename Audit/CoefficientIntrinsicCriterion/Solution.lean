/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionIntrinsic
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm

/-! Comparator solution declarations for CoefficientIntrinsicCriterion. -/

@[expose] public section

namespace PParabolic.Comparator.CoefficientIntrinsicCriterion
end PParabolic.Comparator.CoefficientIntrinsicCriterion

namespace PParabolic.Coefficient

section solution_001

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientIntrinsicCriterion.wienerCriterion_intrinsic (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar),
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha)) ∧
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
              (1 / (k : ℝ)) (by positivity))) := by
  exact _root_.PParabolic.Coefficient.wienerCriterion_intrinsic hn p hp ν Λ ν₁

end solution_001

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientIntrinsicCriterion

end PParabolic.Comparator.CoefficientIntrinsicCriterion
