/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapSpecification
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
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

/-- If `gLp` represents the difference of the bounded outputs (`hrep`), the
norm of the difference of their time-dual representatives is at most `‖gLp‖`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_norm_sub_le {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (u v : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (gLp : Lp ℝ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hrep : (gLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi v :
        Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) : PParabolic.Space n × ℝ → ℝ)) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi v‖ ≤ ‖gLp‖ := by
  have hu := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u).1
  have hv := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi v).1
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_sub_norm_le_lp p hD hDb T hT
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi v)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi v)
    hu hv gLp hrep

end Wiener.Resolutivity.Obstacle
end
