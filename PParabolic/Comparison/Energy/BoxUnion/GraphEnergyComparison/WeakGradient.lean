/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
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

/-- Coherence identifies any weak supersolution gradient with the fixed
candidate gradient and transfers the weak inequality to that candidate. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_supersolution_gradient_identified {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p Ω u)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G ∧
      G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω] H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y) := by
  obtain ⟨G,hG,hpos⟩ := hu.2
  obtain ⟨K,hKm,_hKE,_hKi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hu.1
  have hKG := huniq G hG.1 hG.2
  have hKH := huniq H hH.1 hH.2
  refine ⟨G,hG,hKG.1.symm.trans hKH.1,hpos,?_⟩
  intro φ hφ
  have hGint := (hKG.2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2).2.2
  have hHint := (hKH.2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2).2.2
  have h := hpos φ hφ
  rw [← hGint,hHint] at h
  exact h
end Wiener.Resolutivity.Dirichlet
end
