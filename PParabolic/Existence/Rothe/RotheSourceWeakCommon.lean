/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionSourceFamilyFolded
public import PParabolic.Existence.Rothe.Legacy.RotheWeakCommon
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! One common weak subsequence in the generic source time spaces. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphSpace d)
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakDualAdd d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace d).toModule

def _root_.PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXNormValue {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (x : d.X) : ℝ :=
  @norm d.X (@NormedAddCommGroup.toNorm d.X (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXAdd d)) x

def _root_.PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXStarNormValue {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (x : d.XStar) : ℝ :=
  @norm d.XStar (@NormedAddCommGroup.toNorm d.XStar (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarAdd d)) x

def _root_.PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_graph {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (u : ℕ → d.X) (U : d.X) : Prop :=
  letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXAdd d
  letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace d
  letI : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace d).toModule
  ∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (u j)) atTop (𝓝 (L U))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_dual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (u : ℕ → d.XStar) (U : d.XStar) : Prop :=
  letI : NormedAddCommGroup d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarAdd d
  letI : NormedSpace ℝ d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace d
  letI : Module ℝ d.XStar := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace d).toModule
  ∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (u j)) atTop (𝓝 (L U))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_common_subsequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (bar hat : ℕ → d.X) (der b : ℕ → d.XStar)
    (C : ℝ) (hbar : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXNormValue d (bar j) ≤ C)
    (hhat : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXNormValue d (hat j) ≤ C)
    (hder : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXStarNormValue d (der j) ≤ C)
    (hb : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.cDataExtractionXStarNormValue d (b j) ≤ C)
    (hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar), StrictMono σ ∧
      PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_graph d (fun j => bar (σ j)) U ∧
      PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_graph d (fun j => hat (σ j)) U ∧
      PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_dual d (fun j => der (σ j)) D ∧
      PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_weak_dual d (fun j => b (σ j)) B := by
  have hx : ∃ C : ℝ, ∀ j, ‖bar j‖ ≤ C := ⟨C, hbar⟩
  have hz : ∃ C : ℝ, ∀ j, ‖hat j‖ ≤ C := ⟨C, hhat⟩
  have hd : ∃ C : ℝ, ∀ j, ‖der j‖ ≤ C := ⟨C, hder⟩
  have hB : ∃ C : ℝ, ∀ j, ‖b j‖ ≤ C := ⟨C, hb⟩
  have hcommon := @PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_common_weak_limit_of_gap
    d.V d.H (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakGraphSpace d)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance d.T d.T_pos p
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    bar hat der b hx hz hd hB hgap
  obtain ⟨σ, U, D, B, hσ, hbar', hhat', hder', hb'⟩ := hcommon
  exact ⟨σ, U, D, B, hσ, hbar', hhat', hder', hb'⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_common_subsequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (bar hat : ℕ → d.X) (der b : ℕ → d.XStar)
    (C : ℝ) (hbar : ∀ j, ‖bar j‖ ≤ C) (hhat : ∀ j, ‖hat j‖ ≤ C)
    (hder : ∀ j, ‖der j‖ ≤ C) (hb : ∀ j, ‖b j‖ ≤ C)
    (hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0)) :
    letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXAdd d
    letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace d
    letI : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXSpace d).toModule
    letI : NormedAddCommGroup d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarAdd d
    letI : NormedSpace ℝ d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace d
    letI : Module ℝ d.XStar := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceWeakXStarSpace d).toModule
    ∃ (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar), StrictMono σ ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (bar (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B))) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.cData_rothe_common_subsequence d bar hat der b C hbar hhat hder hb hgap

end Wiener.Existence.Rothe
end
