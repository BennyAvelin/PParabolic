/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleDatum

/-! Extensionality for compactly supported obstacle data on a reference continuation. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.GeneralReference.ObstacleDatum

/-- Obstacle data agree when their defining functions agree. -/
theorem ext_of_function {n : ℕ}
    {D : PParabolic.GeneralReference.ReferenceDomain n} {b : ℝ}
    {ψ χ : PParabolic.GeneralReference.ObstacleDatum D b}
    (h : ψ.function = χ.function) : ψ = χ := by
  cases ψ with
  | mk ψ hn hb hc hs =>
    cases χ with
    | mk χ hn' hb' hc' hs' =>
      dsimp at h
      cases h
      rfl

end PParabolic.GeneralReference.ObstacleDatum
