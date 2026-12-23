/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Coefficient.Resolutivity.Geometry
import PParabolic.Coefficient.Resolutivity.Perron

public section
set_option autoImplicit false

open Set

namespace PParabolic.Coefficient

variable {n : ℕ}

-- BEGIN SIGNED COMMAND
/-- Theorem 1.5 for a supplied global representative. -/
theorem isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f := by
  obtain ⟨b, r, T, hr, hT, -, hΘ⟩ := Internal.exists_resolutivity_reference_cylinder Θ
  exact Internal.isResolutive_of_bounded_source_density hn p ν Λ A _ b T ⟨r, hr, rfl⟩ hT Θ hΘ f
-- END SIGNED COMMAND

end PParabolic.Coefficient
