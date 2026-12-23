/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingSliceData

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
/-- The earlier obstacle and the slice are tested together at the same height and in the same cylinder. -/
def receivingUnionData (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : PParabolic.CapacityDatum n :=
  let d := potentialTestData p Θ hΘ a ha j.val
  let e := receivingSliceData p Θ hΘ a ha j
  { d with
    compactSet := d.compactSet ∪ e.compactSet
    isCompact := d.isCompact.union e.isCompact
    subset := union_subset d.subset e.subset }
-- END SIGNED COMMAND

end Internal

end PParabolic.Coefficient
