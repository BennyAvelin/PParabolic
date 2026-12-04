/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.BoundedConstruction
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
open MeasureTheory
open scoped ENNReal Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ‖PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d‖ = ‖d.q‖ := by
  dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct]
  rw [Lp.norm_toLp]
  change (eLpNorm (fun y => d.q y) ∞ (PParabolic.Existence.Rothe.productMeasure d)).toReal = ‖d.q‖
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  exact (Lp.norm_def d.q).symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.a6NormFromPairing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (hG : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G) :
    ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  have hex : ∃ H : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g H ∧
      ‖H‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :=
    PParabolic.Existence.Internal.source_A6_dual_from_bounded hn p hD hDb hDpos T hT g
  let H : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T := Classical.choose hex
  have hH : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g H := (Classical.choose_spec hex).1
  have hnorm : ‖H‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := (Classical.choose_spec hex).2
  have heq : G = H := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p hD hDb T hT g G H hG hH
  rw [heq]
  exact hnorm

/-- The source time-dual representative of the forcing `q` satisfies the
standard bound in terms of the norm of its cylinder representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSource_norm_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)‖ ≤
      d.T ^ (1 / p.dual.q.toReal) *
        ((volume d.D).toReal ^ (1 / (2 : ℝ)) * ‖d.q‖) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.a6NormFromPairing d.dimension_pos p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
    (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d))
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source d)
  simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_norm] using h

end Wiener.Existence.Rothe
end
