/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LocalEnergy
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Path
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Weak
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.DifferenceTestIdentity
import PParabolic.Regularity.Continuity.Argument.LocalGradientStability.GradientCauchy
import PParabolic.Dirichlet.Resolutivity.Argument.LocalGradientStability.GradientSource
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.GradientCauchy
import PParabolic.Obstacle.Resolutivity.Dirichlet.LocalGradientStability.LocallyUniformDirichletStability
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LimitEquation
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Equation.Weak.JointTest
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

namespace Wiener.Resolutivity.Dirichlet

open Set MeasureTheory Filter Topology Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity.Dirichlet Wiener.Resolutivity.Argument
open scoped ENNReal NNReal

/-- Stability under locally uniform convergence: assuming `hu`, `hbound`, and `huniform`,
the limit is a weak solution with coherent gradients, and on every compactly
contained cylinder the gradients converge in `Lᵖ` and the `p`-fluxes in `Lᵖ'`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd51_parent_node {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j)) ∧
      PParabolic.IsWeakSolution p U v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v H ∧
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
        (_hDc : IsCompact (closure D)) (a c : ℝ) (_hac : a < c),
        IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) →
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) := by
  exact PParabolic.dirichlet_locallyUniform_stability hn p hU M hM u hu hbound v huniform

end Wiener.Resolutivity.Dirichlet
end
