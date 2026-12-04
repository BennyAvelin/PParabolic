/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.ComparisonGeometry

/-! Pointwise maximum and minimum pasting on a spatial box through a closed top time. -/

@[expose] public section
noncomputable section

open Set

namespace PParabolic.Supersolutions.Comparison

/-- Pointwise maximum pasting on `spatialBox lo hi × Ioc s T`. -/
def maxClosedTopPaste {n : ℕ} (lo hi : PParabolic.Space n)
    (s T : ℝ) (v q : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc s T)
    (Classical.propDecidable _) (max (v z) (q z)) (v z)

/-- Pointwise minimum pasting on `spatialBox lo hi × Ioc s T`. -/
def minClosedTopPaste {n : ℕ} (lo hi : PParabolic.Space n)
    (s T : ℝ) (v q : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc s T)
    (Classical.propDecidable _) (min (v z) (q z)) (v z)

end PParabolic.Supersolutions.Comparison
