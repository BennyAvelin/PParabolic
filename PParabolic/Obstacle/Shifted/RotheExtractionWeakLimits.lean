/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheCommonSourceLimits
public import PParabolic.Obstacle.Shifted.RotheExtractionMaps
public import PParabolic.Obstacle.Shifted.RotheTracesData
import PParabolic.Obstacle.Shifted.RotheKnotsTimeBridge
import PParabolic.Obstacle.Shifted.RotheWeakRestriction
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakStarSpace d).toModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVNormedGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVNormedGroup d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVNormedGroup d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.V := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_weak_limits {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC : 0 ≤ C)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hmaps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G)
    (hdata :
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) G) ∧
      (∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)))
    (sigma : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono sigma ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (bar (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (hat (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (der (sigma j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (b (sigma j))) atTop (𝓝 (L B)))) :
    (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))))) atTop (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))))) atTop (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))))) atTop (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d D)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))))) atTop (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d B)))) := by
  have hbarEq (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d (bar (sigma j)) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_bar_eq_of_knots_eq d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
      (u (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) (bar (sigma j)) (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.1
  have hhatEq (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d (hat (sigma j)) = @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq_of_knots_eq d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
      (u (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) (hat (sigma j)) (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.1
  have hderEq (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d (der (sigma j)) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_der_eq_of_knots_eq d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
      (u (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) (der (sigma j)) (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.2.2.1
  have hbEq (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d (b (sigma j)) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_b_eq_of_knots_eq d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))
      (u (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) (b (sigma j)) (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.2.1
  exact ⟨
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_weak_tendsto_image_of_eq (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d) (fun j => bar (sigma j)) U
      (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)))) hcommon.2.1 hbarEq,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_weak_tendsto_image_of_eq (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d) (fun j => hat (sigma j)) U
      (fun j => @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.1 hhatEq,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_weak_tendsto_image_of_eq (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d) (fun j => der (sigma j)) D
      (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.2.1 hderEq,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_weak_tendsto_image_of_eq (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d) (fun j => b (sigma j)) B
      (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.2.2 hbEq⟩

end Wiener.Resolutivity.Obstacle
end
