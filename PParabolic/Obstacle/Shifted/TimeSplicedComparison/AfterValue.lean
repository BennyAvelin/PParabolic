/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterValueProduct
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Joint product value of the second time splice. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwGraphNormedAddGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedAddGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedAddGroup d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedAddGroup d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedAddGroup d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21avwXNormedSpace d)

/-- The after-splice uses the two given joint values on the indicated time intervals. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_splice_value_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x)
    (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => (if y.2 ∈ Set.Ioo (0 : ℝ) t.val then P w1 y else 0) +
        (if y.2 ∈ Set.Ioo t.val d.T then P w2 y else 0) := by
  have hleft := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_valueCut_product_ae n p d P hP w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t
  change (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      if y.2 ∈ Set.Ioo (0 : ℝ) t.val then P w1 y else 0 at hleft
  have hright := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_valueCut_product_ae n p d P hP w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))
  change (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      if y.2 ∈ Set.Ioo t.val d.T then P w2 y else 0 at hright
  have hlinear := P.map_add (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)))
  have hsum := Lp.coeFn_add (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t))
    (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))))
  filter_upwards [hleft, hright, hsum] with y hl hr hs
  change P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))) y = _
  calc
    _ = (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t) +
        P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)))) y :=
      congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) hlinear
    _ = P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t) y +
        P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))) y := hs
    _ = _ := congrArg₂ (fun a b : ℝ => a + b) hl hr

end Wiener.Resolutivity.Obstacle
end
