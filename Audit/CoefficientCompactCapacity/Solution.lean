/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Coefficient.Capacity.ExistsUniqueCompactPotential
public import PParabolic.Coefficient.Capacity.ExistsUniqueParabolicCapacity

/-! Comparator solution declarations for CoefficientCompactCapacity. -/

@[expose] public section

namespace PParabolic.Comparator.CoefficientCompactCapacity
end PParabolic.Comparator.CoefficientCompactCapacity

namespace PParabolic.Coefficient

section solution_001

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientCompactCapacity.existsUnique_compactPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height := by
  exact _root_.PParabolic.Coefficient.existsUnique_compactPotential hn p hp ν Λ ν₁ A d

end solution_001

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientCompactCapacity

end PParabolic.Comparator.CoefficientCompactCapacity

namespace PParabolic.Coefficient

section solution_002

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientCompactCapacity.existsUnique_parabolicCapacity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! m : ℝ, IsRealCapacity p A d m ∧
      ENNReal.ofReal m = sSup (admissibleCapacityMasses p A d) ∧
      ∃ (μ : Measure (continuation d.domain d.bottom)) (u : Space n × ℝ → ℝ),
        (∀ z : continuation d.domain d.bottom,
          (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u ∧
        μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        ENNReal.ofReal m = μ (Subtype.val ⁻¹' d.compactSet) := by
  exact _root_.PParabolic.Coefficient.existsUnique_parabolicCapacity hn p hp ν Λ ν₁ A d

end solution_002

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientCompactCapacity

end PParabolic.Comparator.CoefficientCompactCapacity
