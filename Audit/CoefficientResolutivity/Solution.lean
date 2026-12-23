/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Resolutivity.IsResolutive
public import PParabolic.Coefficient.Resolutivity.IsResolutiveOfLocal
public import PParabolic.Perron.Coefficient.Vocabulary

/-! Comparator solution declarations for CoefficientResolutivity. -/

@[expose] public section

namespace PParabolic.Comparator.CoefficientResolutivity
end PParabolic.Comparator.CoefficientResolutivity

namespace PParabolic.Coefficient

section solution_001

set_option autoImplicit false

open Set

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientResolutivity.isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f := by
  exact _root_.PParabolic.Coefficient.isResolutive hn p ν Λ A Θ f

end solution_001

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientResolutivity

end PParabolic.Comparator.CoefficientResolutivity

namespace PParabolic.Coefficient

section solution_002

set_option autoImplicit false

open Set

open PParabolic.Coefficient

variable {n : ℕ}

theorem _root_.PParabolic.Comparator.CoefficientResolutivity.isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f := by
  exact _root_.PParabolic.Coefficient.isResolutive_of_local hn p ν Λ A Θ hA f

end solution_002

end PParabolic.Coefficient

namespace PParabolic.Comparator.CoefficientResolutivity

end PParabolic.Comparator.CoefficientResolutivity
