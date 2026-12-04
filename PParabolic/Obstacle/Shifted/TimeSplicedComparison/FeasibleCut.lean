/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_obstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (u0 u1 : d.X)
    (h0 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u0 y)
    (h1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u1 y)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P (u0 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0)
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y := by
  let v := u0 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0)
    (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20ValueCutAEOf d P hP (u1 - u0)
    (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hsub := P.map_sub u1 u0
  have hsubFn : (fun y : PParabolic.Space n × ℝ => P (u1 - u0) y) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => P u1 y - P u0 y := by
    have hcoe := Lp.coeFn_sub (P u1) (P u0)
    filter_upwards [hcoe] with y hcoe
    have heq := congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) hsub
    exact heq.trans hcoe
  have hlinear := P.map_add u0
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)
  have haddFn := Lp.coeFn_add (P u0)
    (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s))
  have hpaste : (P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then P u1 y else P u0 y := by
    filter_upwards [hcut, hsubFn, haddFn] with y hcut hsub haddAE
    have hlinearAt := congrArg
      (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) hlinear
    have hzero : (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val = 0 := rfl
    calc
      P v y = (P u0 + P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s)) y := hlinearAt
      _ = P u0 y + P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u1 - u0)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y := haddAE
      _ = P u0 y + (if y.2 ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val
          then P (u1 - u0) y else 0) :=
        congrArg (fun z : ℝ => P u0 y + z) hcut
      _ = if y.2 ∈ Set.Ioc (0 : ℝ) s.val then P u1 y else P u0 y := by
        by_cases hy : y.2 ∈ Set.Ioc (0 : ℝ) s.val
        · have hyInitial : y.2 ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val := by
            simpa [hzero] using hy
          calc
            P u0 y + (if y.2 ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val
                then P (u1 - u0) y else 0) =
              P u0 y + P (u1 - u0) y := by simp only [if_pos hyInitial]
            _ = P u0 y + (P u1 y - P u0 y) :=
              congrArg (fun z : ℝ => P u0 y + z) hsub
            _ = P u1 y := by ring
            _ = if y.2 ∈ Set.Ioc (0 : ℝ) s.val then P u1 y else P u0 y := by
              simp only [if_pos hy]
        · have hyInitial : y.2 ∉ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val := by
            simpa [hzero] using hy
          calc
            P u0 y + (if y.2 ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val
                then P (u1 - u0) y else 0) = P u0 y := by
              simp only [if_neg hyInitial, add_zero]
            _ = if y.2 ∈ Set.Ioc (0 : ℝ) s.val then P u1 y else P u0 y := by
              simp only [if_neg hy]
  filter_upwards [h0, h1, hpaste] with y hy0 hy1 hpaste
  by_cases hs : y.2 ∈ Set.Ioc (0 : ℝ) s.val
  · rw [hpaste, if_pos hs]
    exact hy1
  · rw [hpaste, if_neg hs]
    exact hy0



end Wiener.Resolutivity.Obstacle
end
