/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Equation.Structure

/-! The local field extension used in §10 and Appendix B.2. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The chosen representative on `U`, extended by the Λ-weighted power flux on its complement. -/
def powerFluxExtension (p : Exponent) (Λ : ℝ) (U : Set (Space n × ℝ))
    (A : StructureOperator n) : StructureOperator n := by
  classical
  exact fun z ξ => if z ∈ U then A z ξ else Λ • Equation.pFlux p ξ

end PParabolic.Coefficient.Internal
