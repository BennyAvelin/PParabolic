/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes

/-! Traditional barriers at a boundary point. -/

public section

open Filter Set
open scoped Topology

namespace PParabolic

/-- A positive superparabolic function with zero limit at the given boundary point
and strictly positive lower limit at every other boundary point. -/
@[expose] def IsTraditionalBarrier {n : ℕ} (p : Exponent)
    (Θ : Set (Space n × ℝ)) (ζ : frontier Θ)
    (w : Space n × ℝ → EReal) : Prop :=
  IsSuperparabolic p Θ w ∧
    (∀ z ∈ Θ, 0 < w z) ∧
    Tendsto w (𝓝[Θ] (ζ : Space n × ℝ)) (𝓝 0) ∧
    ∀ ξ ∈ frontier Θ, ξ ≠ (ζ : Space n × ℝ) →
      0 < Filter.liminf w (𝓝[Θ] ξ)

end PParabolic
