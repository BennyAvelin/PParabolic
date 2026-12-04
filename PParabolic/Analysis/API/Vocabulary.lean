/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Perron.Perron
public import PParabolic.Analysis.API.Vocabulary.Core

/-! Shared exponent guards, Perron resolutivity, capacity reception, and domains. -/

@[expose] public section

open Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic

/-- A boundary datum is resolutive when its lower and upper Perron envelopes agree on `U`. -/
def IsResolutive {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) : Prop :=
  ∀ z ∈ U, lowerPerronEnvelope p U f z = upperPerronEnvelope p U f z

/-- The bottom and lateral boundary of a spatial cylinder over `[b, T]`. -/
def parabolicBoundary {n : ℕ} (D : Set (Space n)) (b T : ℝ) : Set (Space n × ℝ) :=
  (closure D ×ˢ {b}) ∪ (frontier D ×ˢ Icc b T)

/-- The comparison boundary is the parabolic boundary of its spatial box. -/
theorem comparisonBoundary_eq_parabolicBoundary {n : ℕ} (lo hi : Space n) (a b : ℝ) :
    Analysis.Comparison.comparisonBoundary lo hi a b =
      parabolicBoundary (Analysis.Comparison.spatialBox lo hi) a b := rfl

/-- The unit spatial cylinder with times strictly between `-1` and `0`. -/
def Examples.terminalCylinder {n : ℕ} : Set (Space n × ℝ) :=
  {z | spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}

end PParabolic
