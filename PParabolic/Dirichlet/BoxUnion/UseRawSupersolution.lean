/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity.Dirichlet

/-- Each solution uses its own coherent solution gradient as a raw supersolution gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.solution_raw_gradients {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j)) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
        PParabolic.IsWeakSupersolutionWith p U (u j) (G j) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) = 0) ∧
        ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) H →
          ∀ (D : Set (PParabolic.Space n)), IsOpen D → ∀ a b : ℝ, a < b →
            IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) → closure (PParabolic.spaceTimeCylinder D a b) ⊆ U →
            G j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] H := by
  classical
  choose G hG heq using fun j => (hu j).2
  refine ⟨G, fun j => ⟨hG j, ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy (hu j).1.1 (hG j), ?_⟩, heq j, ?_⟩⟩
  · intro φ _hφ
    exact (heq j φ).ge
  · intro H hH D hD a b hab hc hsub
    have he := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hD hD (u j) (G j) H
      ((hG j).2 D hD a b hab hc hsub) (hH.2 D hD a b hab hc hsub)).1
    simpa only [inter_self, max_self, min_self] using he
end Wiener.Resolutivity.Dirichlet
