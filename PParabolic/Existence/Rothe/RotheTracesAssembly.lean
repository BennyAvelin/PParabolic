/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesData
import PParabolic.Existence.Rothe.EulerErrorLp
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Integrability of the interpolation gap and restriction of the source dual. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- The affine/step mismatch belongs to the source Hilbert time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerGap_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
    (PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp d N hN u)

/-- The time restriction of the original forcing's time-dual representative. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d))

end Wiener.Existence.Rothe
end
