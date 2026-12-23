/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Capacity.ParabolicCapacity

public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The selected capacity is precisely the real mass satisfying both source descriptions. -/
theorem parabolicCapacity_characterization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) (m : ℝ) :
    (IsRealCapacity p A d m ∧
      ENNReal.ofReal m = sSup (admissibleCapacityMasses p A d) ∧
      ∃ (μ : Measure (continuation d.domain d.bottom)) (u : Space n × ℝ → ℝ),
        (∀ z : continuation d.domain d.bottom,
          (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u ∧
        μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        ENNReal.ofReal m = μ (Subtype.val ⁻¹' d.compactSet)) ↔
      m = parabolicCapacity hn p hp ν Λ ν₁ A d := by
  have h := existsUnique_parabolicCapacity hn p hp ν Λ ν₁ A d
  have hchosen := Classical.choose_spec h.exists
  exact ⟨fun hm => h.unique hm hchosen, fun he => he.symm ▸ hchosen⟩
-- END SIGNED COMMAND

end PParabolic.Coefficient
