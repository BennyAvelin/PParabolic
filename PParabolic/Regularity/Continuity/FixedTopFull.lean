/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
import PParabolic.Regularity.Continuity.IterationGeometry
import PParabolic.Regularity.Continuity.FixedTopAdapter
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section

namespace Wiener.Resolutivity.Regularity

open Wiener.LocalEnergy.Weak

/-- The full-range fixed-top estimate from the degenerate and singular
fixed-top results. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_full_range {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := by
  by_cases hn2 : 2 ≤ n
  · by_cases hpDegenerate : 2 < p.val
    · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_degenerate hn2 p hpDegenerate
    · by_cases hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val
      · by_cases hpHigh : p.val < 2
        · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_singular hn2 p hpLow hpHigh
        · exact PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_of_dr9_iteration_step hn p
      · exact PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_of_dr9_iteration_step hn p
  · exact PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_of_dr9_iteration_step hn p

end Wiener.Resolutivity.Regularity
