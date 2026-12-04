/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Feasibility of the two fixed regularized solutions after a source time splice.

The argument uses the `Ioc` time restriction and the `c20ValueCutAEOf` identity
in place of the `Ioo` cut identity.
The obstacle data remain the fixed source extension in `CData`; all claims
below are on its source-cylinder product measure. -/
@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem cData_c20_cut_obstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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

/-- Both fixed regularized solutions remain feasible after either source time splice.
The product map and both solution objects are fixed across all terminal times. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splices_feasible {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (_hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H)
    (hC14 : ∀ i : Fin 2,
      ContinuousOn (U i) (Set.Icc 0 d.T) ∧ U i 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du i t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u i) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu i y ∧ mu i y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
        (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y)) (G w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu i y * (P (u i) y - d.psiExtension y) = 0)) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ P (u 0 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1 - u 0)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ P (u 1 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0 - u 1)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y) := by
  have hObs0 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 0) y :=
    (hC14 0).2.2.2.2.1
  have hObs1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 1) y :=
    (hC14 1).2.2.2.2.1
  intro s
  constructor
  · exact Wiener.Resolutivity.Obstacle.cData_c20_cut_obstacle d P hP (u 0) (u 1) hObs0 hObs1 s
  · exact Wiener.Resolutivity.Obstacle.cData_c20_cut_obstacle d P hP (u 1) (u 0) hObs1 hObs0 s

end Wiener.Resolutivity.Obstacle
end
