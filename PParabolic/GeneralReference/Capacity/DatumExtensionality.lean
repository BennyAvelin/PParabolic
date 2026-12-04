/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum

/-! Extensionality principles for compact capacity data on reference cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.GeneralReference.CapacityDatum

/-- Capacity data agree when their reference cylinder, height, and compact set agree. -/
theorem ext_of_cylinder_compactSet_height {n : ℕ}
    (a b : PParabolic.GeneralReference.CapacityDatum n)
    (hQ : a.toReferenceCylinder = b.toReferenceCylinder)
    (hh : a.height = b.height) (hK : a.compactSet = b.compactSet) : a = b := by
  cases a with
  | mk q h K hpos hcompact hsubset =>
    cases b with
    | mk q' h' K' hpos' hcompact' hsubset' =>
      simp_all

/-- Capacity data agree when their domain, time interval, height, and compact set agree. -/
theorem ext_of_data {n : ℕ}
    {e d : PParabolic.GeneralReference.CapacityDatum n}
    (hD : e.domain = d.domain) (hb : e.bottom = d.bottom)
    (ht : e.top = d.top) (ha : e.height = d.height)
    (hK : e.compactSet = d.compactSet) : e = d := by
  cases e with
  | mk ec ea eK ehp ehc ehs =>
    cases ec with
    | mk eD eb et ebt =>
      cases d with
      | mk dc da dK dhp dhc dhs =>
        cases dc with
        | mk dD db dt dbt =>
          dsimp at hD hb ht ha hK
          cases hD
          cases hb
          cases ht
          cases ha
          cases hK
          rfl

end PParabolic.GeneralReference.CapacityDatum
