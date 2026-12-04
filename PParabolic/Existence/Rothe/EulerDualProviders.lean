/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Generic source providers for the discrete dual equation. -/

@[expose] public section
namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The bounded source section represents the data source under the source
time-dual pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSourceProvider {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source d

end Wiener.Existence.Rothe
end
