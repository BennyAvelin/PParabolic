/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceMaximum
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

section C18TimePairA4

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18TimePairGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem c18_integral_evo {T : ℝ} (g : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ s, g s ∂PParabolic.FunctionSpaces.timeMeasure T := by
  rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, PParabolic.FunctionSpaces.timeMeasure]
  exact integral_subtype_comap measurableSet_Ioo g

private theorem c18_apply_indicator_ae {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α) (S : Set α)
    (F : α → V →L[ℝ] ℝ) (r z z' : α → V)
    (hr : r =ᵐ[μ] S.indicator z) (hz : z =ᵐ[μ] z') :
    (fun x => F x (r x)) =ᵐ[μ] S.indicator (fun x => F x (z' x)) := by
  filter_upwards [hr, hz] with x hrx hzx
  by_cases hx : x ∈ S
  · have hr' : r x = z x := by simpa only [Set.indicator_of_mem hx] using hrx
    have hi : S.indicator (fun x => F x (z' x)) x = F x (z' x) :=
      Set.indicator_of_mem hx _
    exact (congrArg (fun v : V => F x v) hr').trans
      ((congrArg (fun v : V => F x v) hzx).trans hi.symm)
  · have hr' : r x = 0 := by simpa only [Set.indicator_of_notMem hx] using hrx
    have hi : S.indicator (fun x => F x (z' x)) x = 0 :=
      Set.indicator_of_notMem hx _
    exact (congrArg (fun v : V => F x v) hr').trans ((map_zero (F x)).trans hi.symm)

private theorem c18_integral_cut_slice {T : ℝ} (hT : 0 < T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (f : ℝ → ℝ) :
    (∫ s, (Set.Ioc 0 t.val).indicator f s ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  calc
    (∫ s, (Set.Ioc 0 t.val).indicator f s ∂PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T, (Set.Ioc 0 t.val).indicator f τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T :=
      (c18_integral_evo (T := T) ((Set.Ioc 0 t.val).indicator f)).symm
    _ = ∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,
        ← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)]
      apply integral_congr_ae
      filter_upwards with τ
      rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_time_splice_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w r : d.X) (du : d.XStar) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (r : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc 0 t.val).indicator
        (fun s => PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos w s)) :
    (∫ s, du s (r s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ τ, du τ.val (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  let f : ℝ → ℝ := fun s => du s (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w s))
  have hplus := PParabolic.Obstacle.Internal.sourceTimePositivePart_ae d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos w
  have heq : (fun s : ℝ => du s (r s)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator f :=
    Wiener.Resolutivity.Obstacle.c18_apply_indicator_ae (PParabolic.FunctionSpaces.timeMeasure d.T) (Set.Ioc 0 t.val)
      (fun s => du s) r
      (PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T d.T_pos w)
      (fun s => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w s)) hcut hplus
  exact (integral_congr_ae heq).trans (Wiener.Resolutivity.Obstacle.c18_integral_cut_slice d.T_pos t f)


end C18TimePairA4
end Wiener.Resolutivity.Obstacle
end
