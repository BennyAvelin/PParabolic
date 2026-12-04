/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.CompactCapacity

/-! Parabolic capacity with the named Wiener exponent guard. -/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PParabolic

/-- The finite-cylinder parabolic capacity of a compact capacity datum. -/
def parabolicCapacity :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p → CapacityDatum n → ℝ≥0∞ :=
  @Capacity.Internal.Legacy.Capacity.compactCapacity

end PParabolic
