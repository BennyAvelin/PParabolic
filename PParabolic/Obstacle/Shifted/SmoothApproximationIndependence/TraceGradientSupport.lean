/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3GraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3GraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3SourceTimeComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    CompleteSpace (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) := by
  change CompleteSpace
    (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.timeMeasure T))
  infer_instance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XComplete {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : CompleteSpace d.X := by
  change CompleteSpace
    (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3SourceTimeComplete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- A Cauchy family in the literal source Bochner graph has a zero-trace source
limit. If its fixed joint gradients converge in the product Lp space,
that product limit is exactly the gradient of the source limit. -/
private theorem c26_source_graph_trace_gradient_limit
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uSeq : ℕ → d.X) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (gradLimit : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G)
    (hCauchy : CauchySeq uSeq)
    (hgrad : Tendsto (fun k => G (uSeq k)) atTop (𝓝 gradLimit)) :
    ∃ u : d.X, Tendsto uSeq atTop (𝓝 u) ∧ G u = gradLimit ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) := by
  have hlimit : ∃ u : d.X, Tendsto uSeq atTop (𝓝 u) :=
    cauchySeq_tendsto_of_complete hCauchy
  obtain ⟨u, hu⟩ := hlimit
  have hGcont : Continuous G :=
    @ContinuousLinearMap.continuous ℝ ℝ inferInstance inferInstance (RingHom.id ℝ)
      d.X (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) inferInstance inferInstance
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XModule d) inferInstance G
  have hmap : Tendsto (fun k => G (uSeq k)) atTop (𝓝 (G u)) :=
    hGcont.tendsto u |>.comp hu
  have heq : G u = gradLimit := tendsto_nhds_unique hmap hgrad
  exact ⟨u, hu, heq, hsections.holds u⟩

end Wiener.Resolutivity.Obstacle
end
