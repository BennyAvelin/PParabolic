/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.General.RegularityBackEnd
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section

/-! Combines the dimension-widened limit theorem
`homogeneous_locally_uniform_limit_general` with the regularity theorem
`boundedHomogeneousRegularity_of_fixedTopIntervals`. -/

namespace Wiener.LocalEnergy.Weak

/-- For every dimension `n ≥ 1` and exponent `p`, the fixed-top interval property
implies bounded homogeneous regularity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals_general {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hfix : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p) : PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals hn
    (fun hm p U hU v u hv hb hlim =>
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.homogeneous_locally_uniform_limit_general hm p U hU v u hv hb hlim) p hfix

/-- Bounded homogeneous regularity in the degenerate range, for `n ≥ 2`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_degenerate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) : PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals_general (by omega) p
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_degenerate hn p hp)

/-- Bounded homogeneous regularity in the singular range `2n/(n+1) < p < 2`, for `n ≥ 2`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_singular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals_general (by omega) p
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_singular hn p hpLow hpHigh)

end Wiener.LocalEnergy.Weak
