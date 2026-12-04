/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison

/-! Continuous local comparison without unused dimension or nonquadratic assumptions. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Continuous subsolutions lie below supersolutions, with uniqueness for equal boundary data. -/
theorem PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison {n : ℕ} (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z) :
    (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ u z) ∧
    (PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure D ×ˢ Icc a b, v z = u z) :=
  PParabolic.Supersolutions.Internal.Comparison.continuous_local_cylinder_comparison p _hp D ho hb _hl a b hab v u hvC huC hv hu hbd
