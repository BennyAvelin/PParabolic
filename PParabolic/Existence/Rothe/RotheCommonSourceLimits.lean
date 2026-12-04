/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceWeakCommon
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! A single common weak subsequence for one complete generic Euler family. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceGraphAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceGraphSpace d)
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceDualAdd d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceXStarSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_fixed_family_common_limits {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) (hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hdata :
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) Gmap) ∧
      (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
        (Nat.le_add_left 1 j))) :
    ∃ (sigma : ℕ → ℕ) (U : d.X) (D B : d.XStar), StrictMono sigma ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (bar (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (hat (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (sigma j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (sigma j))) atTop (𝓝 (L B))) := by
  have hp := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_properties hn d epsilon he C u bar hat b der
    flux err Gmap hC Pmap hmaps hdata.1
  rcases hp with ⟨_, _, _, _, _, _, _, hbar, hhat, hder, hb, hgap, _⟩
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_common_subsequence d bar hat der b
    (max C (Real.rpow C (1 / p.val))) hbar hhat hder hb hgap

end Wiener.Existence.Rothe
end
