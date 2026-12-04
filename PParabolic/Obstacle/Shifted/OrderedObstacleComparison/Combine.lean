/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Splicing two fixed solutions in the comparison argument, using the source-cylinder product measure. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceMaximum
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.AddVariationalTests
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.TimePair
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.FluxPair
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18CombineXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18CombineVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18CombineVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18CombineSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18CombineTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_localize_splice_sum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u1 u2 w r : d.X) (du : d.XStar) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (r : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc 0 t.val).indicator
        (fun s => PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos w s))
    (hmask : (G (PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos w) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if P u1 y > P u2 y then G u1 y - G u2 y else 0)
    (hsum : (∫ s, du s (r.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0) :
    (∫ τ, du τ.val (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P u1 y > P u2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G u1 y - G u2 y))) y ∂volume) ≤ 0 := by
  have ht := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_time_splice_pairing d w r du t hcut
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_flux_splice_pairing d P G hG u1 u2
    (PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos w) r t hcut hmask
  exact le_of_eq_of_le (congrArg₂ (fun a b : ℝ => a + b) ht hf).symm hsum


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_combine_spliced_tests {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u1 u2 r v1 v2 : d.X) (du1 du2 : d.XStar)
    (htest1 :
      ((∫ t, du1 t ((v1-u1).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
          (G (v1-u1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v1-u1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (htest2 :
      ((∫ t, du2 t ((v2-u2).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
          (G (v2-u2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v2-u2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hv1 : v1 = u1-r) (hv2 : v2 = u2+r)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (r : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc 0 t.val).indicator
        (fun s => PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (u1-u2) s))
    (hmask : (G (PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (u1-u2)) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if P u1 y > P u2 y then G u1 y - G u2 y else 0) :
    (∫ τ, (du1-du2) τ.val (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((u1-u2).1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P u1 y > P u2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G u1 y - G u2 y))) y ∂volume) ≤ 0 := by
  have hsum := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_add_C15_tests d P G u1 u2 r v1 v2 du1 du2
    htest1 htest2 hv1 hv2).2.2
  exact Wiener.Resolutivity.Obstacle.c18_localize_splice_sum d P G hG u1 u2 (u1-u2) r (du1-du2) t hcut hmask hsum

end Wiener.Resolutivity.Obstacle
end
