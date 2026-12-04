/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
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

@[irreducible] def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) : Type := PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T
@[irreducible] def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (G : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T) : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at G
  exact G
@[irreducible] def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualWrap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier
  exact G
instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrierNormed {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T) := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier
  infer_instance

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying_injective {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Function.Injective (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T) := by
  intro G H h
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
  exact h

private theorem sourceA6_dual_sub_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T)
    (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G₁ G₂ : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T)
    (hpair₁ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G₁))
    (hpair₂ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G₂))
    (G : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (g₁ - g₂) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G)) :
    G = G₁ - G₂ := by
  apply PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying_injective p hD T
  have hpairSub : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (g₁ - g₂)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G₁ - G₂)) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6ResidualPairing_sub p hD hDb T hT g₁ g₂ G₁ G₂ hpair₁ hpair₂
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p hD hDb T hT (g₁ - g₂)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G₁ - G₂)) hpair hpairSub
end Wiener.Resolutivity.Obstacle
end
