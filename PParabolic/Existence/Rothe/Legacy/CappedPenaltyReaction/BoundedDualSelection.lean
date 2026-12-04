/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Each bounded source output has exactly one time-dual representative under
the residual-pairing identity. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_bounded_unique {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃! G : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G) := by
  have hex : ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :=
    @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT g
  refine hex.elim ?_
  intro G hG
  have hwrapped : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualWrap p hD T G)) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualWrap PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier
    exact hG.1
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualWrap p hD T G, hwrapped, ?_⟩
  intro H hH
  apply PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying_injective p hD T
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p hD hDb T hT g
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T H)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualWrap p hD T G)) hH hwrapped

/-- The assigned time-dual element is the unique representative of the bounded
source output under the residual-pairing identity. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_bounded_unique hn p hD hDb hDpos T hT g).exists

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput hn p hD hDb hDpos T hT g)) ∧
    ∀ G : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G) →
        G = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput hn p hD hDb hDpos T hT g := by
  have hchosen := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_bounded_unique hn p hD hDb hDpos T hT g).exists
  refine ⟨hchosen, ?_⟩
  intro G hG
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_bounded_unique hn p hD hDb hDpos T hT g).unique hG hchosen
end Wiener.Resolutivity.Obstacle
end
