/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Sections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.DualBase
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Composition
namespace Wiener
end Wiener


/-! The bounded-residual dual functional statement. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

/-- On a bounded open domain of positive measure, each source and its positive
and negative parts have representing dual functionals with the stated norm,
positivity, and uniqueness properties. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_dual_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃ (G Gplus Gminus : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T),
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (Lp.posPart g) Gplus ∧
      ‖Gplus‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (Lp.negPart g) Gminus ∧
      ‖Gminus‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) → 0 ≤ Gplus t v) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) → 0 ≤ Gminus t v) ∧
      (∀ (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
        (G₁ G₂ : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T),
        (g₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
          (g₂ : PParabolic.Space n × ℝ → ℝ) →
        PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ G₁ →
        PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ G₂ → G₁ = G₂) := by
  exact @PParabolic.Existence.Internal.source_A6_dual_composition_step n hn p D hD hDb hDpos T hT g

end Wiener
end
