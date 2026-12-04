/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterValue
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterPartition
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterObstacleGeneral
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Obstacle bound for the second time splice. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoGraphNormedAddGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedAddGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedAddGroup d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedAddGroup d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedAddGroup d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21aoXNormedSpace d)

private def c21AfterAdmissible {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) : Prop :=
  ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u y

attribute [local irreducible] c21AfterAdmissible

private theorem c21_after_splice_obstacle_core {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x)
    (w1 w2 : d.X) (h1 : c21AfterAdmissible d P w1)
    (h2 : c21AfterAdmissible d P w2) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    c21AfterAdmissible d P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) := by
  classical
  unfold c21AfterAdmissible at h1 h2 ⊢
  let A : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioo (0 : ℝ) t.val}
  let B : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioo t.val d.T}
  have hv := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_splice_value_ae n p d P hP w1 w2 t
  change (fun y => P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    (fun y => (if y ∈ A then P w1 y else 0) + (if y ∈ B then P w2 y else 0)) at hv
  have hp := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_partition_ae n p d t
  change (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, (y ∈ A ∧ y ∉ B) ∨ (y ∉ A ∧ y ∈ B)) at hp
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_obstacle_of_partition n p d
    d.psiExtension (fun y => P w1 y) (fun y => P w2 y)
    (fun y => P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) y) A B
    (inferInstance : DecidablePred (· ∈ A)) (inferInstance : DecidablePred (· ∈ B))
    hv h1 h2 hp

/-- Two functions above the same obstacle have an after-splice above it. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_splice_obstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x)
    (w1 w2 : d.X)
    (h1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w1 y)
    (h2 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w2 y)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) y := by
  have h1' : Wiener.Resolutivity.Obstacle.c21AfterAdmissible d P w1 := by
    unfold Wiener.Resolutivity.Obstacle.c21AfterAdmissible
    exact h1
  have h2' : Wiener.Resolutivity.Obstacle.c21AfterAdmissible d P w2 := by
    unfold Wiener.Resolutivity.Obstacle.c21AfterAdmissible
    exact h2
  have h := @Wiener.Resolutivity.Obstacle.c21_after_splice_obstacle_core n p d P hP w1 w2 h1' h2' t
  unfold Wiener.Resolutivity.Obstacle.c21AfterAdmissible at h
  exact h

end Wiener.Resolutivity.Obstacle
end
