/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Obstacle.Shifted.RotheKnotsTimeBridge
import PParabolic.Obstacle.Shifted.RotheExtractionMaps
import PParabolic.Obstacle.Shifted.RotheExtractionRestriction
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineVNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineVNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208gAffineVSpace d) ⟨p.q_one_lt.le⟩

 theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_affine_bound {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (sigma : ℕ → ℕ)
    (knots : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hat : ℕ → d.X)
    (hcanonical : ∀ j, knots j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (hhatID : ∀ j, (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (by omega) (knots j))
    (hhatBound : ∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val))) :
    ∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos (sigma j + 1) (by omega)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))‖ ≤ M := by
  let R : d.X →L[ℝ] Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d
  have hnorm (z : d.X) : ‖R z‖ = ‖z‖ := by
    change ‖Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T) z‖ = ‖z‖
    exact Lp.norm_compMeasurePreserving z (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  refine ⟨max C (Real.rpow C (1 / p.val)), ?_⟩
  intro j
  have hEq : R (hat (sigma j)) = @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos (sigma j + 1) (by omega)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq_of_knots_eq d (sigma j + 1) (by omega)
      (knots (sigma j))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))
      (hat (sigma j)) (hcanonical (sigma j)) (hhatID (sigma j))
  calc
    _ = ‖R (hat (sigma j))‖ := congrArg norm hEq.symm
    _ = ‖hat (sigma j)‖ := hnorm (hat (sigma j))
    _ ≤ max C (Real.rpow C (1 / p.val)) := hhatBound (sigma j)

end Wiener.Resolutivity.Obstacle
end
