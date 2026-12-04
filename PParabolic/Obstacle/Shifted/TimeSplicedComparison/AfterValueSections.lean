/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterTime
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The joint source value map respects a time cutoff, section by section. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsGraphNormedAddGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedAddGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedAddGroup d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedAddGroup d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedAddGroup d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avsXNormedSpace d)

/-- Apply the value map to one source time cutoff. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_valueCut_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioo s.val t.val then P u (x,r) else 0 := by
  have hcut := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_timeCut_coe n p d u s t
  have hgu := hP u
  have hgv := hP (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t)
  filter_upwards [hcut, hgu, hgv] with r hcut hgu hgv
  by_cases hr : r ∈ Set.Ioo s.val t.val
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hgu, hgv, hmapAE] with x hgu hgv hmap
    simp only [if_pos hr]
    exact hgv.trans (hmap.trans hgu.symm)
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = 0 := by
      simpa only [Set.indicator, if_neg hr] using hcut
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) = 0 := by
      rw [hV]
      exact map_zero _
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hgu, hgv, hmapAE, hzero] with x hgu hgv hmap0 hzero
    simp only [if_neg hr]
    calc
      P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero

end Wiener.Resolutivity.Obstacle
end
