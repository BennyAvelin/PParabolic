/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Reference

/-!
Defines the centered auxiliary cylinder and the pasted upper competitor for Wiener
sufficiency. The competitor uses the capped ray expression through the joining time.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The centered artificial cylinder in the sufficiency proof. -/
def barrierCylinder (n : ℕ) (d τ : ℝ) (hd : 0 < d) (hτ : 0 < τ) :
    ReferenceCylinder n :=
  ⟨ReferenceDomain.ofBall d hd, -τ, τ, by linarith⟩

/-- The actual pasted function, with its ray value retained at the joining time. -/
def upperBarrier (d : CapacityDatum n) (c M : ℝ)
    (V : continuation d.domain d.bottom → ℝ) (z : Space n × ℝ) : EReal :=
  if hz : z ∈ continuation d.domain d.bottom ∧ z.2 ≤ d.top then
    (min M (c + d.height - V ⟨z, hz.1⟩) : ℝ)
  else M

end PParabolic.Coefficient.Internal
