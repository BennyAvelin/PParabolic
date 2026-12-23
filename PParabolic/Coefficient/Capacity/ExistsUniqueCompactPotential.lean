/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
import PParabolic.Coefficient.Capacity.Reference

public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- The compact-obstacle balayage has a unique height-bounded real representative on the ray. -/
theorem existsUnique_compactPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height := by
  obtain ⟨u, hu, -⟩ := Internal.compactBalayageWeak hn p hp ν Λ ν₁ A _ _ (compactObstacle d) d.height
    d.height_pos.le (Set.indicator_le_self' fun _ _ => d.height_pos.le) (.inr ⟨d, rfl, rfl, rfl⟩)
  exact ⟨fun z => u z, hu, fun v hv =>
    funext fun z => EReal.coe_injective ((hv z).1.trans (hu z).1.symm)⟩
-- END SIGNED COMMAND

end PParabolic.Coefficient
