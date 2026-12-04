/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Capacity.CompactCapacityHeightConsistency

/-! Monotonicity of parabolic capacity in the positive height. -/

@[expose] public section

namespace PParabolic

/-- Increasing the positive height of a capacity datum increases its capacity. -/
theorem parabolicCapacity_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) (a₁ a₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ ≤ a₂) :
    Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        { d with height := a₁, height_pos := ha₁ } ≤
      Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        { d with height := a₂, height_pos := ha₂ } :=
  (Capacity.Internal.Capacity.compactCapacity_height_monotonicity hn p hp d a₁ a₂
    ha₁ ha₂ ha).1

end PParabolic
