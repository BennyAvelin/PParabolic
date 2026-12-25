/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The admissible time-spliced competitors for the comparison. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21GraphNormedAddGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21GraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21RestrictedMemLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    MemLp ((Set.Ioo s.val t.val).indicator (fun τ : ℝ => u.1 τ))
      p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  (Lp.memLp u).indicator measurableSet_Ioo.nullMeasurableSet

private theorem c21TimeCut_coe {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun τ : ℝ => (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 τ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioo s.val t.val).indicator (fun τ : ℝ => u.1 τ) := by
  let _ : NullSingletonClass (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hs := Ioo_ae_eq_Ioc (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (a := s.val) (b := t.val)
  filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t, hs] with r hr he
  have hi : r ∈ Set.Ioo s.val t.val ↔ r ∈ Set.Ioc s.val t.val := he
  by_cases hm : r ∈ Set.Ioo s.val t.val
  · exact hr.trans ((Set.indicator_of_mem (hi.mp hm) _).trans (Set.indicator_of_mem hm _).symm)
  · have hm' : r ∉ Set.Ioc s.val t.val := fun h => hm (hi.mpr h)
    exact hr.trans ((Set.indicator_of_notMem hm' _).trans (Set.indicator_of_notMem hm _).symm)

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))

private theorem c21SpliceBefore_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t).1 r =
        (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w2.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w1.1 r) r := by
  have hsum := Lp.coeFn_add
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)))
  filter_upwards [hsum,
    c21TimeCut_coe d w2 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t,
    c21TimeCut_coe d w1 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))] with r hadd h2 h1
  change (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))).1 r = _
  calc
    _ = (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t).1 r +
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))).1 r := hadd
    _ = _ := congrArg₂ (fun a b => a + b) h2 h1

private theorem c21SpliceAfter_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t).1 r =
        (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w1.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w2.1 r) r := by
  have hsum := Lp.coeFn_add
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)))
  filter_upwards [hsum,
    c21TimeCut_coe d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t,
    c21TimeCut_coe d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))] with r hadd h1 h2
  change (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))).1 r = _
  calc
    _ = (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w1 ((PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)) t).1 r +
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w2 t ((PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))).1 r := hadd
    _ = _ := congrArg₂ (fun a b => a + b) h1 h2

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_splice_competitor_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w1 w2 : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∃ v1 v2 : d.X,
      v1 = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t ∧ v2 = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t).1 r =
      (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w2.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w1.1 r) r) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t).1 r =
      (Set.Ioo (0 : ℝ) t.val).indicator (fun r : ℝ => w1.1 r) r +
        (Set.Ioo t.val d.T).indicator (fun r : ℝ => w2.1 r) r) :=
  by
  exact ⟨⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w1 w2 t, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w1 w2 t, rfl, rfl⟩,
    Wiener.Resolutivity.Obstacle.c21SpliceBefore_sections d w1 w2 t,
    Wiener.Resolutivity.Obstacle.c21SpliceAfter_sections d w1 w2 t⟩

end Wiener.Resolutivity.Obstacle
end
