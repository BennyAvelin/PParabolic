/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Boundary.Regular.BarrierCharacterization

/-! Native continuous comparison applications for the soda-can source tests. -/

public section

namespace PParabolic.Manuscript.SodaCan.Prerequisites

/-- The real continuous comparison on a compactly contained rectangular cylinder.
For `p > 2`, the dimension threshold in the native KL96 comparison is automatic. -/
theorem continuous_weak_box_comparison {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (D : Set (PParabolic.Space n)) (hopen : IsOpen D)
    (hbounded : Bornology.IsBounded D)
    (hlipschitz : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvContinuous : ContinuousOn v (closure D ×ˢ Set.Icc a b))
    (huContinuous : ContinuousOn u (closure D ×ˢ Set.Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Set.Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Set.Ioo a b) u)
    (hboundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Set.Icc a b), v z ≤ u z) :
    (∀ z ∈ closure D ×ˢ Set.Icc a b, v z ≤ u z) ∧
      (PParabolic.IsWeakSolution p (D ×ˢ Set.Ioo a b) v →
       PParabolic.IsWeakSolution p (D ×ˢ Set.Ioo a b) u →
       (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Set.Icc a b), v z = u z) →
       ∀ z ∈ closure D ×ˢ Set.Icc a b, v z = u z) :=
  PParabolic.Supersolutions.Internal.Comparison.continuous_local_cylinder_comparison
    p hp D hopen hbounded hlipschitz a b hab v u hvContinuous huContinuous hv hu hboundary

/-- A real continuous weak supersolution is the corresponding native
superparabolic potential; this is the degenerate comparison use in v1. -/
theorem continuous_weak_supersolution_is_superparabolic {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hopen : IsOpen U)
    (f : PParabolic.Space n × ℝ → ℝ) (hcontinuous : ContinuousOn f U)
    (hweak : PParabolic.IsWeakSupersolution p U f) :
    PParabolic.IsSuperparabolic p U (fun z => (f z : EReal)) :=
  PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn p U hopen f hcontinuous hweak

end PParabolic.Manuscript.SodaCan.Prerequisites

#print axioms PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_box_comparison
#print axioms PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_supersolution_is_superparabolic
