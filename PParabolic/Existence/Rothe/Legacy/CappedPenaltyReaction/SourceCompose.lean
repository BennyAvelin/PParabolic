/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapMonotonicity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapPairing
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceEvaluation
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

/-- Assuming `hF` identifies the values of `F` with the source graph values and
`hpositive` gives a nonnegative coefficient, the penalty map composed with `F`
has a continuous time-dual representative with the stated pairing and
monotonicity identities. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Source_composition {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (F : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T →L[ℝ] Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpositive : ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)), 0 ≤ h y) :
    ∃ B : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T,
      (∀ u, ∃ g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)),
        ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
          fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - psi y)) ∧
        PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (B u))) ∧
      Continuous B ∧
      (∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (B u) t (v t) ∂PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - psi y) * F v y
          ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) ∧
      (∀ u v, 0 ≤ ∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (B u) t ((u - v) t) -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (B v) t ((u - v) t) ∂PParabolic.FunctionSpaces.timeMeasure T) := by
  refine ⟨(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi) ∘ F, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi (F u), ?_, ?_⟩
    · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi (F u)
    · exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi (F u)).1
  · exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_continuous hn p hD hDb hDpos T hT epsilon he h psi hh hpsi).comp F.continuous
  · intro u v
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_pairing_eq hn p hD hDb hDpos T hT epsilon he h psi hh hpsi (F u) (F v) v (hF v)
  · intro u v
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (F u - F v) (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD ((u - v) t) x := by
      rw [← F.map_sub u v]
      exact hF (u - v)
    have hmono := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_pairing_nonnegative n hn p D hD hDb hDpos T hT
      epsilon he h psi hh hpsi hpositive (F u) (F v) (u - v) hsections
    have heval := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDual_difference_evaluation n p D hD T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi (F u))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi (F v))
      (u - v)
    exact hmono.trans_eq heval
end Wiener.Resolutivity.Obstacle
end
