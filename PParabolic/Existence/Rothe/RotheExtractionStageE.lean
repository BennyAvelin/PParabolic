/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionSum
public import PParabolic.Existence.Rothe.RotheExtractionRestriction
public import PParabolic.Existence.Rothe.RotheCommonSourceLimits
public import PParabolic.Existence.Rothe.RotheTracesData
public import PParabolic.Existence.Rothe.RotheTracesQ
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The extraction stage collecting common weak limits and the weak derivative. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageVTimeGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionStageGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageVTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionStageGraphAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionStageGraphSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualTimeGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionStageDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- The weak extraction package for one obstacle-penalty parameter. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionStageE {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (J : d.V →L[ℝ] d.H) :
    ∀ (epsilon : ℝ), 0 < epsilon → Prop :=
  fun epsilon he =>
    let family := fun (N : ℕ) (hN : 1 ≤ N) =>
      PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots d.dimension_pos d epsilon he N hN;
    ∃ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      StrictMono N ∧
      (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (by have hj := hN j; omega)
          (family (N j) (hN j))‖ ≤ M) ∧
      Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
        J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
          PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) atTop
        (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j)
          (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
            (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (by have hj := hN j; omega)
          (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j)
          (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j)
          (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
      f + b = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d ∧
      (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))

end Wiener.Existence.Rothe
end
