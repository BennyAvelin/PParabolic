/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.DualCore
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.BoundedConstruction
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10PenaltyDensity_norm_bound {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (T : ℝ) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (epsilon : ℝ) (he : 0 < epsilon)
    (value : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hg : (g : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (value y - psi y)) :
    ‖g‖ ≤ ‖hh.toLp h‖ := by
  have hpoint : ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)),
      ‖g y‖ ≤ ‖hh.toLp h y‖ := by
    filter_upwards [hg, hh.coeFn_toLp] with y hy hcoeff
    have hscalar :
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (value y - psi y)‖ ≤ ‖h y‖ := by
      have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds
        (epsilon := epsilon) (s := value y - psi y) he
      have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (value y - psi y)| ≤ 1 :=
        abs_le.mpr ⟨hb.1, hb.2.trans (by norm_num)⟩
      change |h y * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (value y - psi y)| ≤ |h y|
      rw [abs_mul]
      calc
        |h y| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (value y - psi y)| ≤
            |h y| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |h y| := mul_one _
    calc
      ‖g y‖ = ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (value y - psi y)‖ :=
        congrArg (fun z : ℝ => ‖z‖) hy
      _ ≤ ‖h y‖ := hscalar
      _ = ‖hh.toLp h y‖ := congrArg (fun z : ℝ => ‖z‖) hcoeff.symm
  exact Lp.norm_le_norm_of_ae_le hpoint

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10A6Dual_bound_of_pairing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G) :
    ‖G‖ ≤ (T ^ (1 / p.dual.q.toReal) *
      (volume D).toReal ^ (1 / (2 : ℝ))) * ‖g‖ := by
  have hA6 : ∃ G0 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G0 ∧
      ‖G0‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :=
    @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT g
  obtain ⟨G0, hG0, hG0norm⟩ := hA6
  have hEq : G = G0 :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p hD hDb T hT g G G0 hpair hG0
  rw [hEq]
  calc
    ‖G0‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := hG0norm
    _ = (T ^ (1 / p.dual.q.toReal) *
        (volume D).toReal ^ (1 / (2 : ℝ))) * ‖g‖ := by ring

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10CappedReaction_dual_bound {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (epsilon : ℝ) (he : 0 < epsilon)
    (value : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hg : (g : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (value y - psi y))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G) :
    ‖G‖ ≤ (T ^ (1 / p.dual.q.toReal) *
      (volume D).toReal ^ (1 / (2 : ℝ))) * ‖hh.toLp h‖ := by
  have hgNorm := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10PenaltyDensity_norm_bound T h psi hh epsilon he value g hg
  have hG := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10A6Dual_bound_of_pairing hn p hD hDb hDpos T hT g G hpair
  calc
    ‖G‖ ≤ (T ^ (1 / p.dual.q.toReal) *
        (volume D).toReal ^ (1 / (2 : ℝ))) * ‖g‖ := hG
    _ ≤ (T ^ (1 / p.dual.q.toReal) *
        (volume D).toReal ^ (1 / (2 : ℝ))) * ‖hh.toLp h‖ := by
      gcongr

end Wiener.Resolutivity.Obstacle
end
