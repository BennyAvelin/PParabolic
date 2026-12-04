/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Regularity.Continuity.BackwardMeasureToPoint
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron


public section
noncomputable section

open MeasureTheory Set Filter Wiener LocalEnergy.Weak LocalEnergy.Degenerate
open scoped ENNReal NNReal Topology

namespace Wiener.Resolutivity.Perron

/-- Assuming `hu` is the weak supersolution condition, the solution is bounded
below by `μ` almost everywhere on the backward cylinder, and the low-level set
has measure at most a fraction `ν` of that cylinder's measure, the solution is
at least `μ + a * M` almost everywhere on the backward cylinder of radius
`3 * r / 4`. The estimate holds in every spatial dimension. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Perron.exists_measureToPoint_backward_all_dimensions (n : ℕ) (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (r : ℝ), 0 < r →
      ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr4a_parent n hn p a M ha ha1 hM

end Wiener.Resolutivity.Perron
end
