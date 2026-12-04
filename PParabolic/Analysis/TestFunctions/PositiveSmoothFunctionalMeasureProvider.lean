/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory
namespace Wiener.PotentialTheory.PositiveSmoothFunctionalMeasureProvider
end Wiener.PotentialTheory.PositiveSmoothFunctionalMeasureProvider


open MeasureTheory Wiener Wiener.PotentialTheory

public theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.PositiveSmoothFunctionalMeasureProvider.existsUnique_regularMeasure_of_positive_smoothTest
    (n : ℕ) (_hn : 2 ≤ n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z : PParabolic.Space n × ℝ, 0 ≤ φ.val z) → 0 ≤ T φ) :
    ∃! μ : MeasureTheory.Measure U,
      MeasureTheory.IsLocallyFiniteMeasure μ ∧ MeasureTheory.Measure.Regular μ ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          T φ = ∫ z : U, φ.val z.val ∂μ := by
  exact PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.existsUnique_regularMeasure_of_positive_smoothTest n _hn U hU T hT
