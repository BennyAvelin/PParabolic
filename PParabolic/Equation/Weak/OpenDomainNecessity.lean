/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Scaling.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Weak

/-- Characterization of the weak predicates on an explicitly open domain. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weak_definitions_on_open_domain {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) :
    IsOpen U ∧
    (PParabolic.IsWeakSupersolution p U u ↔
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) →
          0 ≤ ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
    (PParabolic.IsWeakSubsolution p U u ↔
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) →
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ≤ 0) ∧
    (PParabolic.IsWeakSolution p U u ↔
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0) ∧
    (PParabolic.IsPParabolic p U u ↔ ContinuousOn u U ∧ PParabolic.IsWeakSolution p U u) := by
  exact ⟨hU, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
end Wiener.LocalEnergy.Weak
