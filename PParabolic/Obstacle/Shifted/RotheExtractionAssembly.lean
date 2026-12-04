/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheExtractionStageE
public import PParabolic.Obstacle.Shifted.RotheCommonSourceLimits
import PParabolic.Obstacle.Shifted.RotheExtractionWeakOutput
import PParabolic.Obstacle.Shifted.RotheExtractionBalanceDerivative
import PParabolic.Obstacle.Shifted.RotheExtractionBalanceCompose
import PParabolic.Obstacle.Shifted.RotheExtractionDerivativeOutput
import PParabolic.Obstacle.Shifted.RotheExtractionAffineBound
import PParabolic.Obstacle.Shifted.RotheExtractionStrictIndex
import PParabolic.Obstacle.Shifted.RotheExtractionQAverage
import PParabolic.Obstacle.Shifted.RotheExtractionSelectedGap
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyErrorGap
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.JointMaps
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionStarSpace d).toModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVNormedGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVNormedGroup d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVNormedGroup d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualTimeLpGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualTimeLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.V := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx3CompositionVSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_from_common_limits {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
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
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionStageE hn d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) epsilon he := by
  have hp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_source_family_properties hn d epsilon he C u bar hat b der flux err G
    hC P hmaps hdata.1
  have hweak := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_weak_output hn d epsilon he C u bar hat b der flux err G
    hC P hmaps hdata sigma U D B hcommon
  have hbd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_balance_derivative hn d epsilon he C u bar hat b der flux err G
    hC P hmaps hdata sigma U D B hcommon
  have hbalance := hbd.1
  have hderivative := hbd.2
  have haffine := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_affine_bound hn d epsilon he C sigma u hat
    hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
  have hgap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_selected_gap hn d epsilon he C u bar hat b der flux err G
    hC P hmaps hdata sigma hcommon.1
  refine ⟨(fun j => sigma j + 1), (fun j => Nat.le_add_left 1 (sigma j)),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d D,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d B, ?_⟩
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_index_strict hcommon.1, haffine, hgap.2, hbalance.1,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_qAverage_limit d sigma hcommon.1,
    hweak.1, hweak.2.1, hweak.2.2.1, hweak.2.2.2, hbalance.2, hderivative⟩


end Wiener.Resolutivity.Obstacle
end
