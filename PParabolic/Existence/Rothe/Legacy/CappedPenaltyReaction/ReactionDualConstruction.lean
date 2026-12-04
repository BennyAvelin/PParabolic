/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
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

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
    letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
    letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
    letI : Module ℝ d.X := @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
    letI : TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d
    ∃ h : PParabolic.Space n × ℝ → ℝ,
      Measurable h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ᵐ y ∂(volume.restrict d.Q), h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x) ∧
        (∀ u, ‖F u‖ ≤ ‖u‖) ∧
        ∀ epsilon : ℝ, ∀ _he : 0 < epsilon,
          ((Measurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
            Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
            Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
            (∀ s, -1 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ∧ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ≤ 0) ∧
            (∀ s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
              (1 / epsilon) * |s - t|)) ∧
          ((∀ y s, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s =
              -h y * min (max (-s) 0 / epsilon) 1) ∧
            Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h z.1 z.2) ∧
            (∀ y, Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y)) ∧
            (∀ y s, -h y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s ∧
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s ≤ 0) ∧
            (∀ y s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s -
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y t| ≤ (h y / epsilon) * |s - t|))) ∧
          ∃ B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD d.T,
            (∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
              ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
                fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
              PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B u))) ∧
            Continuous B ∧
            (∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD
                d.T (B u) t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
            (∀ u v, 0 ≤ ∫ t,
                PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B u) t ((u - v).val t) -
                PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B v) t ((u - v).val t)
                  ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  refine (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_step2 d).elim ?_
  intro h hp
  refine ⟨h, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  refine hp.2.2.2.elim ?_
  intro F hF
  refine ⟨F, hF.1, hF.2.1, ?_⟩
  intro epsilon he
  exact ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenalty_step1_properties epsilon he h hp.1 hp.2.1, hF.2.2 epsilon he⟩
end Wiener.Resolutivity.Obstacle
end
