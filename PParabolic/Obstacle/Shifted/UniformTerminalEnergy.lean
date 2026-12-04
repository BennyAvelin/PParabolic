/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyIdentity
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.Pointwise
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

/-- The tested equation and its contact and forcing bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P w y)
    (hmu : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hEquation : ∀ v : d.X,
      (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm v y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hcontact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P w y - d.psiExtension y) = 0)
    (hbarrier : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P w y ∧ P w y ≤ 0 ∧ -y.2 * ‖d.q‖ ≤ P w y) :
    (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
          else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * P w y ≤ 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2) := by
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_energy_identity d P Gm hP hG w f U mu hU hU0 hweak hEquation,
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pointwise_bounds d P hP w mu hObstacle hmu hcontact hbarrier).1,
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pointwise_bounds d P hP w mu hObstacle hmu hcontact hbarrier).2⟩

end Wiener.Resolutivity.Obstacle
end
