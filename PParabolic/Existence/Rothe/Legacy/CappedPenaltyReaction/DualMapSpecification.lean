/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.BoundedDualSelection
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The time-dual representative assigned to the capped source output. -/
@[irreducible] def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)) → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T :=
  fun u => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput hn p hD hDb hDpos T hT
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u)

/-- The map's value satisfies the residual-pairing identity for the bounded
capped output and is its unique time-dual representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (u : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u)) ∧
    ∀ G : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G) →
        G = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput_spec hn p hD hDb hDpos T hT
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u)

end Wiener.Resolutivity.Obstacle
end
