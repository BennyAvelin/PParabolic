/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Hot.Delayed
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Normalized spatial slice averages on centered balls. -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace PParabolic.Regularity

/-- (manuscript, `full:normalized-harnack-assembly`). The literal physical spatial average on the
centered ball, with the real volume in its denominator.
-/
def spatialAverage {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ) (r t : ℝ) : ℝ :=
  (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 r, u (x, t)

end PParabolic.Regularity
