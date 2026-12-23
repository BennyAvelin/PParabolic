/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Coefficient.Resolutivity.IsResolutive

public section
set_option autoImplicit false

open Set

namespace PParabolic.Coefficient

variable {n : ℕ}

-- BEGIN SIGNED COMMAND
/-- Theorem 1.5 when the field is initially given only on the open set. -/
theorem isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f := by
  obtain ⟨B, hB, _, hiff⟩ := exists_globalResolutivityExtension_isResolutive_iff p ν Λ Θ A hA
  let : IsResolutivityStructure p ν Λ B := hB
  exact (hiff f).2 (isResolutive hn p ν Λ B Θ f)
-- END SIGNED COMMAND

end PParabolic.Coefficient
