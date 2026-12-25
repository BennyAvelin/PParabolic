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


open PParabolic.Obstacle.Internal.Resolutivity.Obstacle in
private theorem rothe_extraction_primal_weak_image {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (seq : ℕ → d.X) (limit : d.X)
    (image : ℕ → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hweak : ∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (seq j)) atTop (𝓝 (L limit)))
    (himage : ∀ j, rotheExtractionRestrictionV d (seq j) = image j)
    (L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ) :
    Tendsto (fun j => L (image j)) atTop (𝓝 (L (rotheExtractionRestrictionV d limit))) :=
  @rothe_weak_tendsto_image_of_eq d.X _ (rx2WeakXNormed d) (rx2WeakXSpace d)
    (rx2WeakVTimeLpGroup d) (rx2WeakVTimeLpSpace d) (rotheExtractionRestrictionV d)
    seq limit image hweak himage L

open PParabolic.Obstacle.Internal.Resolutivity.Obstacle in
private theorem rothe_extraction_dual_weak_image {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (seq : ℕ → d.XStar) (limit : d.XStar)
    (image : ℕ → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hweak : ∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (seq j)) atTop (𝓝 (L limit)))
    (himage : ∀ j, rotheExtractionRestrictionDual d (seq j) = image j)
    (L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ) :
    Tendsto (fun j => L (image j)) atTop (𝓝 (L (rotheExtractionRestrictionDual d limit))) :=
  @rothe_weak_tendsto_image_of_eq d.XStar _ (rx2WeakStarNormed d) (rx2WeakStarSpace d)
    (rx2WeakDualTimeLpGroup d) (rx2WeakDualTimeLpSpace d) (rotheExtractionRestrictionDual d)
    seq limit image hweak himage L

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
    let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
    let N (j : ℕ) := sigma j + 1
    let hN (j : ℕ) : 1 ≤ N j := Nat.le_add_left 1 (sigma j)
    let knots (j : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots
      hn d epsilon he (N j) (hN j)
    let barImage (j : ℕ) : Lp d.V p.q μ :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (knots j)
    let hatImage (j : ℕ) : Lp d.V p.q μ :=
      @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVNormedGroup d)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2WeakVSpace d)
        p d.T d.T_pos (N j) (Nat.succ_pos (sigma j)) (knots j)
    let derImage (j : ℕ) : Lp (StrongDual ℝ d.V) p.dual.q μ :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (knots j)
    let bImage (j : ℕ) : Lp (StrongDual ℝ d.V) p.dual.q μ :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (knots j)
    (∀ L : Lp d.V p.q μ →L[ℝ] ℝ,
      Tendsto (fun j => L (barImage j)) atTop
        (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp d.V p.q μ →L[ℝ] ℝ,
      Tendsto (fun j => L (hatImage j)) atTop
        (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q μ →L[ℝ] ℝ,
      Tendsto (fun j => L (derImage j)) atTop
        (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d D)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q μ →L[ℝ] ℝ,
      Tendsto (fun j => L (bImage j)) atTop
        (𝓝 (L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d B)))) := by
  intro μ N hN knots barImage hatImage derImage bImage
  have hknots (j : ℕ) : u (sigma j) = knots j := hdata.2 (sigma j)
  have hbarEq (j : ℕ) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d (bar (sigma j)) = barImage j := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_bar_eq_of_knots_eq
      d (N j) (hN j) (u (sigma j)) (knots j) (bar (sigma j)) (hknots j) (hdata.1 (sigma j)).2.1
  have hhatEq (j : ℕ) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionV d (hat (sigma j)) = hatImage j := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq_of_knots_eq
      d (N j) (hN j) (u (sigma j)) (knots j) (hat (sigma j)) (hknots j) (hdata.1 (sigma j)).2.2.1
  have hderEq (j : ℕ) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d (der (sigma j)) = derImage j := by
    change _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (knots j)
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_der_eq_of_knots_eq
      d (N j) (hN j) (u (sigma j)) (knots j) (der (sigma j)) (hknots j) (hdata.1 (sigma j)).2.2.2.2.1
  have hbEq (j : ℕ) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionRestrictionDual d (b (sigma j)) = bImage j := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_b_eq_of_knots_eq
      d epsilon he (N j) (hN j) (u (sigma j)) (knots j) (b (sigma j)) (hknots j) (hdata.1 (sigma j)).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    exact rothe_extraction_primal_weak_image d (fun j => bar (sigma j)) U barImage hcommon.2.1 hbarEq L
  · intro L
    exact rothe_extraction_primal_weak_image d (fun j => hat (sigma j)) U hatImage hcommon.2.2.1 hhatEq L
  · intro L
    exact rothe_extraction_dual_weak_image d (fun j => der (sigma j)) D derImage hcommon.2.2.2.1 hderEq L
  · intro L
    exact rothe_extraction_dual_weak_image d (fun j => b (sigma j)) B bImage hcommon.2.2.2.2 hbEq L

end Wiener.Resolutivity.Obstacle
end
