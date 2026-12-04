/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheCommonSourceLimits
public import PParabolic.Existence.Rothe.RotheExtractionMaps
public import PParabolic.Existence.Rothe.RotheKnotsTimeBridge
public import PParabolic.Existence.Rothe.RotheTracesData
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Weak limits of Euler traces along one common subsequence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakVTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakVTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakGraphSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- A continuous linear image of a weakly convergent sequence converges weakly
when its image is given by an identified sequence. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_weak_tendsto_image_of_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (seq : ℕ → E) (limit : E) (image : ℕ → F)
    (hweak : ∀ L : E →L[ℝ] ℝ,
      Tendsto (fun j => L (seq j)) atTop (𝓝 (L limit)))
    (himage : ∀ j, T (seq j) = image j)
    (L : F →L[ℝ] ℝ) :
    Tendsto (fun j => L (image j)) atTop (𝓝 (L (T limit))) := by
  have h := hweak (L.comp T)
  simpa only [ContinuousLinearMap.comp_apply, himage] using h

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The four step and affine traces inherit weak convergence along the common
subsequence of a generic complete Euler family. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_weak_limits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (_hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (_hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hdata :
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) Gmap) ∧
      (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he
        (j + 1) (Nat.le_add_left 1 j)))
    (sigma : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono sigma ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (bar (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (hat (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (sigma j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (sigma j))) atTop (𝓝 (L B)))) :
    (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))))) atTop
        (𝓝 (L (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
          (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
          (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))))) atTop
        (𝓝 (L (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))))) atTop
        (𝓝 (L (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D)))) ∧
    (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))))) atTop
        (𝓝 (L (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d B)))) := by
  have hbarEq (j : ℕ) :
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d (bar (sigma j)) =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_bar_eq_of_knots_eq d (sigma j + 1)
      (Nat.le_add_left 1 (sigma j)) (u (sigma j))
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))) (bar (sigma j))
      (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.1
  have hhatEq (j : ℕ) :
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d (hat (sigma j)) =
        @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_hat_eq_of_knots_eq d (sigma j + 1)
      (Nat.le_add_left 1 (sigma j)) (u (sigma j))
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))) (hat (sigma j))
      (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.1
  have hderEq (j : ℕ) :
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d (der (sigma j)) =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_der_eq_of_knots_eq d (sigma j + 1)
      (Nat.le_add_left 1 (sigma j)) (u (sigma j))
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))) (der (sigma j))
      (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.2.2.1
  have hbEq (j : ℕ) :
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d (b (sigma j)) =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_b_eq_of_knots_eq d epsilon he (sigma j + 1)
      (Nat.le_add_left 1 (sigma j)) (u (sigma j))
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))) (b (sigma j))
      (hdata.2 (sigma j)) (hdata.1 (sigma j)).2.2.2.1
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · intro L
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_weak_tendsto_image_of_eq (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d)
      (fun j => bar (sigma j)) U
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j)))) hcommon.2.1 hbarEq L
  · intro L
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_weak_tendsto_image_of_eq (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d)
      (fun j => hat (sigma j)) U
      (fun j => @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
          (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
          (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p d.T d.T_pos (sigma j + 1) (Nat.succ_pos (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.1 hhatEq L
  · intro L
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_weak_tendsto_image_of_eq (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d)
      (fun j => der (sigma j)) D
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.2.1 hderEq L
  · intro L
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_weak_tendsto_image_of_eq (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d)
      (fun j => b (sigma j)) B
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j)))) hcommon.2.2.2.2 hbEq L

end Wiener.Existence.Rothe
end
