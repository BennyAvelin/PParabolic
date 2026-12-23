/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Capacity.CompactPotential

public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The selected real function is precisely the height-bounded realization of the literal balayage. -/
theorem compactPotential_characterization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (v : continuation d.domain d.bottom → ℝ) :
    (∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height) ↔
      v = compactPotential hn p hp ν Λ ν₁ A d := by
  have h := existsUnique_compactPotential hn p hp ν Λ ν₁ A d
  have hchosen := Classical.choose_spec h.exists
  exact ⟨fun hv => h.unique hv hchosen, fun he => he.symm ▸ hchosen⟩
-- END SIGNED COMMAND

end PParabolic.Coefficient
