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

-- BEGIN SIGNED COMMAND
/-- Divergence to positive infinity of the real partial sums starting with paper index one. -/
def DivergesWienerSeries (f : {j : ℕ // 0 < j} → ℝ) : Prop :=
  Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f ⟨k + 1, Nat.succ_pos k⟩) atTop atTop
-- END SIGNED COMMAND

end PParabolic.Coefficient
