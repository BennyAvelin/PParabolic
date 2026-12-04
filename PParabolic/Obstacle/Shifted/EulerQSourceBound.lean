/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerQSourceBound
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.BoundedConstruction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourceGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourceGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourceDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

private theorem cDataEulerQProduct_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d‖ = ‖d.q‖ := by
  dsimp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct]
  rw [Lp.norm_toLp]
  change (eLpNorm (fun y => d.q y) ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))).toReal = ‖d.q‖
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact (Lp.norm_def d.q).symm

private theorem a6NormFromPairing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (hG : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G) :
    ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) * ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  have hex : ∃ H : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g H ∧
      ‖H‖ ≤ T ^ (1 / p.dual.q.toReal) * ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :=
    PParabolic.Existence.Internal.source_A6_dual_from_bounded hn p hD hDb hDpos T hT g
  let H : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T := Classical.choose hex
  have hH : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g H := (Classical.choose_spec hex).1
  have hnorm : ‖H‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := (Classical.choose_spec hex).2
  have heq : G = H := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p hD hDb T hT g G H hG hH
  rw [heq]
  exact hnorm

/-- The source time-dual representative of the original bounded forcing `q`
satisfies the stated norm bound. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerQSource_norm_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤
      d.T ^ (1 / p.dual.q.toReal) *
        ((volume d.D).toReal ^ (1 / (2 : ℝ)) * ‖d.q‖) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerQSource_norm_bound
    (↑d : PParabolic.RotheData n p)
  have hn := congrArg (fun f : d.XStar => ‖f‖) (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)
  exact hn.le.trans h

end Wiener.Resolutivity.Obstacle
end
