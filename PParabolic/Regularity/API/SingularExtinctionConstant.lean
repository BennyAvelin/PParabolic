/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Singular.Extinction.Basic

/-! The singular extinction constant without an unused dimension hypothesis. -/

@[expose] public section

noncomputable section

namespace PParabolic.Regularity.LocalEnergy.Singular

/-- The structural extinction constant given by the singular torsion formula. -/
def singularExtinctionConstant (n : ℕ) (p : PParabolic.Exponent) (_hp : p.val < 2) : ℝ :=
  (7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p /
    (((7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p -
      (6 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) ^
        (2 - p.val) *
      ((2 - p.val) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p))

end PParabolic.Regularity.LocalEnergy.Singular
