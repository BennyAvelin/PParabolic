/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueQ
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1ValueCutsXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1ValueCutsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Linearity identifies the difference inside a joint product cut. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_cut_map_difference {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : d.X →L[ℝ] Lp E p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (v w : d.X)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (A (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (v-w) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) :
      PParabolic.Space n × ℝ → E) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then A (v-w) y else 0) :
    (A (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (v-w) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) :
      PParabolic.Space n × ℝ → E) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then A v y-A w y else 0 := by
  have hsub := A.map_sub v w
  have hsubAE : (A (v-w) : PParabolic.Space n × ℝ → E) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => A v y-A w y := by
    filter_upwards [Lp.coeFn_sub (A v) (A w)] with y hy
    exact (congrArg (fun z : Lp E p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) hsub).trans hy
  filter_upwards [hcut, hsubAE] with y hc hs
  by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
  · simp only [if_pos ht] at hc ⊢
    exact hc.trans hs
  · simpa only [if_neg ht] using hc

/-- The two opposite cuts cancel the fixed source forcing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_q_sum_from_cuts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (u0 u1 : d.X) (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ y, d.q y * P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
    (∫ y, d.q y * P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = 0 := by
  have hcut0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_cut_map_difference d P u1 u0 s
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20ValueCutAEOf d P hP (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have hcut1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_cut_map_difference d P u0 u1 s
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20ValueCutAEOf d P hP (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have hq : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  let q := hq.toLp (d.q : PParabolic.Space n × ℝ → ℝ)
  have hqAE : (q : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] d.q := hq.coeFn_toLp
  have hreplace (z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
      (∫ y, d.q y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, q y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hqAE] with y hy
    exact congrArg (fun a : ℝ => a*z y) hy.symm
  let z0 := P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  let z1 := P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have hqsum := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_product_cut_q_cancel d q (P u0) (P u1) z0 z1 s hcut0 hcut1
  exact (congrArg₂ (fun a b : ℝ => a+b) (hreplace z0) (hreplace z1)).trans hqsum

end Wiener.Resolutivity.Obstacle
end
