/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionWeakLimits
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Public weak convergence output for the common Euler subsequence. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputVTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputVTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- The four weak trace limits obtained from one common subsequence. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_weak_output {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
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
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputGraphSpace d
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputVTimeAdd d
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputVTimeSpace d
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualAdd d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualSpace d
    letI : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      PParabolic.Existence.Internal.Existence.Rothe.extractionWeakOutputDualTimeSpace d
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
  exact PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_weak_limits d epsilon he C u bar hat b der flux err
    Gmap hC Pmap hmaps hdata sigma U D B hcommon

end Wiener.Existence.Rothe
end
