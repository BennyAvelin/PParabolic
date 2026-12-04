/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.TimeSplicedComparisonForRegularizedSolutions
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let u₂ : d.X := s₂.lim.u
    let U₂ : ℝ → d.H := s₂.ULimit
    let g₀ := s₁.maps.G s₁.lim.u
    let g₁ := s₁.maps.G u₂
    let E := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y) - PParabolic.Existence.Internal.shiftedFlux p sigma B y (g₁ y)
    (1 / 2 : ℝ) * ‖s₁.ULimit t.val-U₂ t.val‖ ^ 2 +
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₀ y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₁ y)) (g₀ y-g₁ y) else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then ‖E y‖ * ‖g₀ y-g₁ y‖ else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_step2 d N hN B hB hC sigma hsigma s₁ s₂ t
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Wiener.Resolutivity.Obstacle
end
