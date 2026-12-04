/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceSections
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21IdentifyGraphGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21IdentifyGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

/-- The restricted-difference tests are the source's literal indicator splices. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitors_eq_splices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w₀ w₁ : d.X) (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (w₀+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (w₁-w₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w₀ w₁ s) ∧
    (w₁+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (w₀-w₁) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₀ w₁ s) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w₀ w₁ s).1 r =
      (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₁.1 r) r +
      (Set.Ioo s.val d.T).indicator (fun r => w₀.1 r) r) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₀ w₁ s).1 r =
      (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₀.1 r) r +
      (Set.Ioo s.val d.T).indicator (fun r => w₁.1 r) r) := by
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_splice_competitor_sections d w₀ w₁ s
  refine ⟨?_,?_,hs.2.1,hs.2.2⟩
  · apply Lp.ext
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_source_sections d w₀ w₁ s,hs.2.1] with r hcut hsplice
    exact hcut.trans hsplice.symm
  · apply Lp.ext
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_source_sections d w₁ w₀ s,hs.2.2] with r hcut hsplice
    exact hcut.trans hsplice.symm

end Wiener.Resolutivity.Obstacle
end
