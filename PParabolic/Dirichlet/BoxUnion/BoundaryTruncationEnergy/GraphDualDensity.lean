/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphSpanDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SpanTimeDual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Supported smooth generator tests identify the actual source graph dual
profiles on a common almost-everywhere time set. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_dual_ae_of_generator_tests {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (f d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (htests : ∀ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) (_hpos : ∀ x, 0 ≤ ψ x)
      (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
        (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * f t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * d t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] d := by
  classical
  let S : Set (PParabolic.MixedGraph p hD) := {v | ∃ (ψ : PParabolic.Space n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D),
    (∀ x, 0 ≤ ψ x) ∧ v = ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
      (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩}
  have hS : Dense ((Submodule.span ℝ S : Submodule ℝ (PParabolic.MixedGraph p hD)) : Set (PParabolic.MixedGraph p hD)) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_nonnegative_smooth_graph_span_dense hn p hD
  have htest : ∀ v ∈ S, ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b → (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * f t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * d t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    intro v hv θ hθ hcθ hsθ
    obtain ⟨ψ,hψ,hcψ,hsψ,hpos,heq⟩ := hv
    subst v
    exact htests ψ hψ hcψ hsψ hpos θ hθ hcθ hsθ
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_time_profiles_ae_eq_of_spanning_tests f d hf hd S hS htest
end Wiener.Resolutivity.Dirichlet
