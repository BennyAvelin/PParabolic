/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.SourceCompose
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

instance (priority := 2000) _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (inferInstance : MeasurableSpace ℝ) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

instance (priority := 2000) _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (inferInstance : MeasurableSpace ℝ) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

instance (priority := 3000) _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d))))

/-- The source penalty defines a continuous monotone map into the time-dual space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_step2 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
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
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
  let _ : NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
  let _ : Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T) :=
    @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
  let _ : TopologicalSpace (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d
  have hDb : Bornology.IsBounded d.D := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d
  have hDpos : 0 < volume d.D := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  refine (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_step1 d).elim ?_
  intro h hp
  obtain ⟨hm, hn, hpin, _⟩ := hp
  have hhvol : MemLp h ∞ (volume.restrict d.Q) :=
    (memLp_congr_ae hpin).mpr ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).1.pos_part)
  have hh : MemLp h ∞ μ := by
    change MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hhvol
  have hpsi : AEStronglyMeasurable d.psiExtension μ :=
    d.psiExtension_smooth.continuous.aestronglyMeasurable
  have hpositive : ∀ᵐ y ∂μ, 0 ≤ h y := Filter.Eventually.of_forall hn
  refine (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding n p d.D hD hDb d.T).elim ?_
  intro F hF
  refine ⟨h, hm, hn, hpin, F, hF.1, hF.2, ?_⟩
  intro epsilon he
  exact @PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Source_composition n d.dimension_pos p d.D hD hDb hDpos d.T d.T_pos
    F hF.1 epsilon he h d.psiExtension hh hpsi hpositive

end Wiener.Resolutivity.Obstacle
end
