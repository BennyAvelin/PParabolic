/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.RotheExtractionPaths
import PParabolic.Existence.Rothe.Legacy.RotheWeakCommon
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Obstacle.Shifted.EulerInterpolants
import PParabolic.Obstacle.Shifted.EulerEnergy
import PParabolic.Obstacle.Shifted.EulerUniformEnergyMaster
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.FunctionSpaces.TimeDependent.AffineBoundaryIdentity
import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar := by
  change NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
  exact @MeasureTheory.Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) _
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonDualNormedAddCommGroup d)
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar := by
  letI : NormedAddCommGroup d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedAddCommGroup d
  change NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
  exact @MeasureTheory.Lp.instNormedSpace ℝ (StrongDual ℝ d.V) _ p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonDualNormedAddCommGroup d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonDualNormedSpace d)
    ⟨p.dual.q_one_lt.le⟩

private def cDataExtractionXNormValue {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (x : d.X) : ℝ :=
  @norm d.X (@NormedAddCommGroup.toNorm d.X (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d)) x

private def cDataExtractionXStarNormValue {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (x : d.XStar) : ℝ :=
  @norm d.XStar (@NormedAddCommGroup.toNorm d.XStar
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedAddCommGroup d)) x

private def cData_rothe_weak_graph {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (U : d.X) : Prop :=
  letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
  letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
  letI : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
  ∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (u j)) atTop (𝓝 (L U))

private def cData_rothe_weak_dual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.XStar) (U : d.XStar) : Prop :=
  letI : NormedAddCommGroup d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedAddCommGroup d
  letI : NormedSpace ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedSpace d
  letI : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedSpace d).toModule
  ∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (u j)) atTop (𝓝 (L U))

private theorem cData_rothe_common_subsequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (bar hat : ℕ → d.X) (der b : ℕ → d.XStar)
    (C : ℝ) (hbar : ∀ j, cDataExtractionXNormValue d (bar j) ≤ C)
    (hhat : ∀ j, cDataExtractionXNormValue d (hat j) ≤ C)
    (hder : ∀ j, cDataExtractionXStarNormValue d (der j) ≤ C)
    (hb : ∀ j, cDataExtractionXStarNormValue d (b j) ≤ C)
    (hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar), StrictMono σ ∧
      cData_rothe_weak_graph d (fun j => bar (σ j)) U ∧
      cData_rothe_weak_graph d (fun j => hat (σ j)) U ∧
      cData_rothe_weak_dual d (fun j => der (σ j)) D ∧
      cData_rothe_weak_dual d (fun j => b (σ j)) B := by
  let : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let : CompleteSpace d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hx : ∃ C : ℝ, ∀ j, ‖bar j‖ ≤ C := ⟨C, hbar⟩
  have hz : ∃ C : ℝ, ∀ j, ‖hat j‖ ≤ C := ⟨C, hhat⟩
  have hd : ∃ C : ℝ, ∀ j, ‖der j‖ ≤ C := ⟨C, hder⟩
  have hB : ∃ C : ℝ, ∀ j, ‖b j‖ ≤ C := ⟨C, hb⟩
  have hcommon := @PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_common_weak_limit_of_gap d.V d.H
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance d.T d.T_pos p
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    bar hat der b hx hz hd hB hgap
  obtain ⟨σ, U, D, B, hσ, hx, hz, hd, hb⟩ := hcommon
  refine ⟨σ, U, D, B, hσ, ?_, ?_, ?_, ?_⟩
  · exact hx
  · exact hz
  · exact hd
  · exact hb

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_common_subsequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (bar hat : ℕ → d.X) (der b : ℕ → d.XStar)
    (C : ℝ) (hbar : ∀ j, ‖bar j‖ ≤ C)
    (hhat : ∀ j, ‖hat j‖ ≤ C)
    (hder : ∀ j, ‖der j‖ ≤ C)
    (hb : ∀ j, ‖b j‖ ≤ C)
    (hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0)) :
    letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
    letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
    letI : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
    letI : NormedAddCommGroup d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedAddCommGroup d
    letI : NormedSpace ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedSpace d
    letI : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonTimeDualNormedSpace d).toModule
    ∃ (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar), StrictMono σ ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (bar (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B))) := by
  exact Wiener.Resolutivity.Obstacle.cData_rothe_common_subsequence d bar hat der b C hbar hhat hder hb hgap

end Wiener.Resolutivity.Obstacle
end
