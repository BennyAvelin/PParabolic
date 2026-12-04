/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The canonical solution equation tested by the time-restricted limit solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_energy_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gm u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (w.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hEquation : ∀ v : d.X,
      (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y))
          (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (Gm w y))
            (Gm w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * P w y else 0)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let s₀ := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  have htime (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : s₀.val ≤ s.val := by
    simpa [s₀, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using s.property.1
  intro s
  have hA3 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20A3EnergyForPath d w f U hU hweak s₀ s (htime s)
  have hpair := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedPairing d w f s₀ s (htime s)
  have hUinit : ‖U s₀‖ ^ 2 = 0 := by simp [s₀, hU0]
  have hUinit' : (1 / 2 : ℝ) * ‖U s₀‖ ^ 2 = 0 := by rw [hUinit, mul_zero]
  have htimepair :
      (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s).1 r)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) = (1 / 2 : ℝ) * ‖U s‖ ^ 2 := by
    calc
      _ = ∫ τ, f.1 τ.val (w.1 τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s₀ s := hpair
      _ = (1 / 2 : ℝ) * ‖U s‖ ^ 2 := by
        calc
          _ = (1 / 2 : ℝ) * ‖U s‖ ^ 2 - (1 / 2 : ℝ) * ‖U s₀‖ ^ 2 := hA3.symm
          _ = (1 / 2 : ℝ) * ‖U s‖ ^ 2 := by rw [hUinit']; ring
  have hGcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20GradientCutAEOf d Gm hG w s₀ s
  have hPcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20ValueCutAEOf d P hP w s₀ s
  have htested := hEquation (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s)
  have hflux :
      (∫ y, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y))
        (Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s) y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (Gm w y))
          (Gm w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hGcut] with y hy
    have hs₀ : s₀.val = 0 := by simp [s₀]
    rw [hs₀] at hy
    by_cases hs : y.2 ∈ Set.Ioc s₀.val s.val
    · have hs' : y.2 ∈ Set.Ioc (0 : ℝ) s.val := by simpa [hs₀] using hs
      rw [hy]
      simp [hs']
    · have hs' : y.2 ∉ Set.Ioc (0 : ℝ) s.val := by simpa [hs₀] using hs
      rw [hy]
      simp [hs']
  have hsource :
      (∫ y, (d.q y + mu y) *
        P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s) y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        (d.q y + mu y) * P w y else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hPcut] with y hy
    have hs₀ : s₀.val = 0 := by simp [s₀]
    rw [hs₀] at hy
    by_cases hs : y.2 ∈ Set.Ioc s₀.val s.val
    · have hs' : y.2 ∈ Set.Ioc (0 : ℝ) s.val := by simpa [hs₀] using hs
      rw [hy]
      simp [hs']
    · have hs' : y.2 ∉ Set.Ioc (0 : ℝ) s.val := by simpa [hs₀] using hs
      rw [hy]
      simp [hs']
  calc
    (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (Gm w y))
            (Gm w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s).1 r)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y))
          (Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s) y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by rw [htimepair, ← hflux]
    _ = ∫ y, (d.q y + mu y) * P
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
          simpa only [add_zero, zero_add] using htested
    _ = _ := hsource

end Wiener.Resolutivity.Obstacle
end
