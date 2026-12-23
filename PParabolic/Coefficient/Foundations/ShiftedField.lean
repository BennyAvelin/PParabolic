/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Equation.Structure

/-! Flux increments for a prescribed background gradient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The shifted flux at background gradient `a`. -/
def shiftedField (A : StructureOperator n) (a : Space n × ℝ → HilbertVec n) :
    StructureOperator n :=
  fun z ξ => A z (a z + ξ) - A z (a z)

/-- The difference between the flux increments based at `a` and `c` for the same
field. -/
def shiftedFluxError (A : StructureOperator n) (a c : Space n × ℝ → HilbertVec n) :
    StructureOperator n :=
  fun z ξ => shiftedField A a z ξ - shiftedField A c z ξ

end PParabolic.Coefficient.Internal
