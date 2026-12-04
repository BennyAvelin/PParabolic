/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_source_flux_classes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (g₀ g₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₀ y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p sigma B y (g₁ y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ y, PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₀ y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y) =
      PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₀ y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₁ y)) ∧
    (∀ y, PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₀ y) - PParabolic.Existence.Internal.shiftedFlux p sigma B y (g₁ y) =
      (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₀ y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₁ y)) +
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y) - PParabolic.Existence.Internal.shiftedFlux p sigma B y (g₁ y))) := by
  have h₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d g₀
  have h₁ : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p sigma B y (g₁ y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩) g₁
  have h₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d g₁
  refine ⟨h₀,h₁,h₂,?_,?_⟩
  · intro y
    simp only [PParabolic.Existence.Internal.shiftedFlux]
    abel
  · intro y
    simp only [PParabolic.Existence.Internal.shiftedFlux]
    abel

end Wiener.Resolutivity.Obstacle
end
