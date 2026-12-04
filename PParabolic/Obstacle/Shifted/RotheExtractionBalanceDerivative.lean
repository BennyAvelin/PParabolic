/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheCommonSourceLimits
public import PParabolic.Obstacle.Shifted.RotheExtractionMaps
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Obstacle.Shifted.RotheExtractionBalanceCompose
import PParabolic.Obstacle.Shifted.RotheExtractionDerivativeOutput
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
open MeasureTheory Filter Set
open scoped Topology ENNReal
open Wiener.Evolution

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeStarSpace d).toModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVNormedGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVNormedGroup d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVNormedGroup d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.V := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rxf4BalanceDerivativeVSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_balance_derivative {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC : 0 ≤ C)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmaps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G)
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
  ((∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (sigma j + 1) (Nat.le_add_left 1 (sigma j))) ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d D + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d B =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d) ∧
  (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d D) t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U) t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  constructor
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_balance_outputs hn d epsilon he C u bar hat b der flux err G
      hC P hmaps hdata sigma U D B hcommon
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_derivative_output hn d epsilon he C u bar hat b der flux err G
      hC P hmaps hdata sigma U D B hcommon

end Wiener.Resolutivity.Obstacle
end
