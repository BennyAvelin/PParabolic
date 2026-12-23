/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

namespace Internal

-- BEGIN SIGNED COMMAND
/-- The receiving radius at the positive paper index. -/
def receivingRadius (p : Exponent) (j : {j : ℕ // 0 < j}) : ℝ :=
  (intrinsicTime j.val) ^ (2 / p.val)
-- END SIGNED COMMAND

end Internal

end PParabolic.Coefficient
