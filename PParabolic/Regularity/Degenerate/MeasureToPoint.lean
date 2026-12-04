/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CenteredTransfer
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The measure-to-point lemma. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

/-- Source measure-to-point estimate. The spatial shrink factor depends only
on p; the measure threshold is fixed before r, z0, mu, U, and the original data. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.measure_to_point :
    ∀ (p : PParabolic.Exponent), ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (a M : ℝ), 0 < a → a < 1 → 0 < M →
      ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (c*r) p), μ+a*M ≤ u y := by
  intro p
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p,(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds p).1,
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds p).2.trans (by norm_num),?_⟩
  intro n hn a M ha ha1 hM
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_centered_threshold n hn p a M ha ha1 hM

end Wiener.LocalEnergy.Degenerate
