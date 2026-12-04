/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.WeakGradient
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralCoherence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- Any weak lateral supersolution with this source formula has exactly its
smooth spatial gradient, and its weak inequality holds with that gradient. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_weak_gradient_identified {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω) (B : PParabolic.Space n → ℝ)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (c ε A L t₀ : ℝ)
    (hu : PParabolic.IsWeakSupersolution p Ω
      (fun y => c+ε+A*B y.1+L*|y.2-t₀|)) :
    let u : PParabolic.Space n × ℝ → ℝ := fun y => c+ε+A*B y.1+L*|y.2-t₀|
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G ∧
      G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω] H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) := by
  have hH := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_coherent_gradient p Ω B hB c ε A L t₀
  exact ⟨hH, PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_supersolution_gradient_identified p hΩ _ hu _ hH⟩
end Wiener.Resolutivity.Dirichlet
end
