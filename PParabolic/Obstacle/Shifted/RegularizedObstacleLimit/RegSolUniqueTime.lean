/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splice_time_energy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w : d.X) (f : d.XStar)
    (V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hV : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (w.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1 / 2 : ℝ) * ‖V s‖ ^ 2 := by
  let s₀ := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  have htime (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : s₀.val ≤ s.val := by
    simpa [s₀, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using s.property.1
  intro s
  have hA3 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20A3EnergyForPath d w f V hV hweak s₀ s (htime s)
  have hpair := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedPairing d w f s₀ s (htime s)
  have hVinit : ‖V s₀‖ ^ 2 = 0 := by simp [s₀, hV0]
  have hVinit' : (1 / 2 : ℝ) * ‖V s₀‖ ^ 2 = 0 := by rw [hVinit, mul_zero]
  calc
    (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d w s₀ s).1 r)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (w.1 τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s₀ s := hpair
    _ = (1 / 2 : ℝ) * ‖V s‖ ^ 2 - (1 / 2 : ℝ) * ‖V s₀‖ ^ 2 := hA3.symm
    _ = (1 / 2 : ℝ) * ‖V s‖ ^ 2 := by rw [hVinit']; ring

end Wiener.Resolutivity.Obstacle
end
