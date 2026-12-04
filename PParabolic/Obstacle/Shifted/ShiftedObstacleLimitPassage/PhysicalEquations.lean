/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedDistribution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_test_inequality {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) (φ : PParabolic.Analysis.smoothTestSubmodule g.Q)
    (hφ : ∀ y, 0 ≤ φ.val y) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y)
      g.μ ∧
    0 ≤ ∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y
      ∂g.μ := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_test_inequality (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z φ hφ

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_test_equality_on {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ))
    (O : Set (PParabolic.Space n × ℝ)) (hOopen : IsOpen O) (hO : O ⊆ g.Q)
    (M : ℝ) (hM : g.T * ‖data.q‖ < M) (hconst : ∀ y ∈ O, data.psi y = -M)
    (φ : PParabolic.Analysis.smoothTestSubmodule O) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y)
      (g.μ.restrict O) ∧
    (∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y
      ∂g.μ.restrict O) = 0 := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_test_equality_on (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z O hOopen hO M hM hconst φ

end Wiener.Resolutivity.Obstacle
end
