/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueValueCuts
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueFlux
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1FluxCutsXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1FluxCutsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem rgu1_shift_flux_nonneg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a z y : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a) () z -
      PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a) () y) (z-y) := by
  have hs : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    simpa only [if_neg (not_le_of_gt hp)] using d.delta_range
  by_cases heq : z = y
  · subst y
    simp only [sub_self, inner_zero_left, le_refl]
  · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hs hd a z y heq).le

/-- The sum of the flux terms of the two opposite cuts is nonpositive. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_flux_sum_nonpos {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u0 u1 : d.X) (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u0 y))
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0 := by
  have hcut0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_cut_map_difference d G u1 u0 s
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20GradientCutAEOf d G hG (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have hcut1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_cut_map_difference d G u0 u1 s
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20GradientCutAEOf d G hG (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have hm0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (G u0)
  have hm1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (G u1)
  let F0 : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hm0.toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u0 y))
  let F1 : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hm1.toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
  have hf0 : (F0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u0 y) := hm0.coeFn_toLp
  have hf1 : (F1 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) := hm1.coeFn_toLp
  have hpoint (y : PParabolic.Space n × ℝ) :
      0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u0 y)) (G u1 y-G u0 y) :=
    Wiener.Resolutivity.Obstacle.rgu1_shift_flux_nonneg d (d.aExtension y) (G u1 y) (G u0 y)
  have hmono : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ inner ℝ (F1 y-F0 y) (G u1 y-G u0 y) := by
    filter_upwards [hf0, hf1] with y h0 h1
    have heq := congrArg₂ (fun a b : PParabolic.HilbertVec n =>
      inner ℝ (a-b) (G u1 y-G u0 y)) h1 h0
    exact (hpoint y).trans heq.ge
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_product_cut_flux_identity_nonneg d F0 F1 (G u0) (G u1)
    _ _ s hcut0 hcut1 hmono
  have hreplace0 : (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u0 y))
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y, inner ℝ (F0 y)
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hf0] with y hy
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1-u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)) hy.symm
  have hreplace1 : (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y, inner ℝ (F1 y)
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hf1] with y hy
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z
      (G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u0-u1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)) hy.symm
  exact (congrArg₂ (fun a b : ℝ => a+b) hreplace0 hreplace1).le.trans
    (hf.1.le.trans (neg_nonpos.mpr hf.2))
end Wiener.Resolutivity.Obstacle
end
