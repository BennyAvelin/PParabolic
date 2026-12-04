/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Perron.Perron

/-! Boundary regularity through convergence of the upper Perron envelope. -/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace PParabolic

/-- Every continuous boundary datum is attained by the upper Perron envelope at this point. -/
def IsRegularBoundaryPoint {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (ζ : frontier U) : Prop :=
  ∀ f : C(frontier U, ℝ),
    Tendsto (upperPerronEnvelope p U f)
      (𝓝[U] (ζ : Space n × ℝ)) (𝓝 (f ζ : EReal))

end PParabolic
