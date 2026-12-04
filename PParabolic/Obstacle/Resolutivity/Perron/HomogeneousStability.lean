/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The Perron-block homogeneous stability result follows from the corresponding Dirichlet-block theorem. -/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Obstacle.Resolutivity.Dirichlet.HomogeneousLocalStability
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

namespace Wiener.Resolutivity.Perron

open Set MeasureTheory Filter Topology Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity.Dirichlet
open scoped ENNReal NNReal

/-- Homogeneous weak solutions are stable under locally uniform convergence;
the output gradient is the distributional spatial gradient of the specified
limit function. The Perron-block result is obtained by composition with the
Dirichlet-block theorem. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Perron.dd5_homogeneous_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (uSeq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (uSeq j))
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧
      ∀ j, ∀ᵐ z ∂volume.restrict U, ‖uSeq j z‖ ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn uSeq u atTop K) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSolution p U u ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd5_homogeneous_stability
    hn p hU uSeq hu hbounded u huniform

end Wiener.Resolutivity.Perron
end
