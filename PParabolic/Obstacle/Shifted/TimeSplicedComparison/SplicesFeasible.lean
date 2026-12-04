/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterObstacle
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.BeforeObstacle
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Admissibility of the first time splice used in the comparison. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpGraphNormedAddGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedAddGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedAddGroup d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedAddGroup d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedAddGroup d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21bpXNormedSpace d)

/-- The same before-splice is in X, has spatial zero trace and measurable
time cutoffs, and stays above the common obstacle. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_both_splices_feasible {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x)
    (w1 w2 : d.X)
    (h1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w1 y)
    (h2 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w2 y)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∃ v1 v2 : d.X,
      v1 = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t ∧ v2 = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t).1 r =
      (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w2.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w1.1 r) r) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t).1 r =
      (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w1.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w2.1 r) r) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t) y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) y) := by
  have hs := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_splice_competitor_sections n p d w1 w2 t
  exact ⟨hs.1, hs.2.1, hs.2.2,
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_before_splice_obstacle n p d P hP w1 w2 h1 h2 t,
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_splice_obstacle n p d P hP w1 w2 h1 h2 t⟩

end Wiener.Resolutivity.Obstacle
end
