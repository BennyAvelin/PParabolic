/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum

/-! The canonical capacity datum of height one over a compact subset of a reference cylinder. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.GeneralReference.CapacityDatum

/-- The height-one capacity datum associated to a compact subset of a reference cylinder. -/
def ofCompactUnitHeight {n : ℕ}
    (Q : PParabolic.GeneralReference.ReferenceCylinder n)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.GeneralReference.cylinder Q) :
    PParabolic.GeneralReference.CapacityDatum n :=
  { toReferenceCylinder := Q
    height := 1
    compactSet := K
    height_pos := by norm_num
    isCompact := hK
    subset := hKQ }

end PParabolic.GeneralReference.CapacityDatum
