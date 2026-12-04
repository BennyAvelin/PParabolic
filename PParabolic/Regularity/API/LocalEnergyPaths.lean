/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Regularity.Degenerate.SourceEnergyData

/-! Local energy paths with the named energy exponent guard. -/

@[expose] public section

namespace PParabolic.Regularity.LocalEnergy.Degenerate

/-- Local Sobolev profiles and full energy paths agree with the given value and gradient. -/
noncomputable def HasLocalEnergyPaths :
    {n : ℕ} → 2 ≤ n → (p : PParabolic.Exponent) → PParabolic.IsEnergyExponent n p →
      Set (PParabolic.Space n) → ℝ → ℝ → (PParabolic.Space n × ℝ → ℝ) →
      (PParabolic.Space n × ℝ → PParabolic.HilbertVec n) → Prop :=
  @PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths

end PParabolic.Regularity.LocalEnergy.Degenerate
