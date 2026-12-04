/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Supersolutions.Majorants

/-! Provider-specific bounds for the selected whole-space compact balayage. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.WholeSpaceCompactBalayageBounds

/-- The whole-space compact balayage lies between zero and its obstacle height. -/
theorem whole_space_balayage_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.GeneralReference.wholeSpaceCompactBalayage
          hn p hp hp₂ K hK a ha z ∧
      PParabolic.GeneralReference.wholeSpaceCompactBalayage
          hn p hp hp₂ K hK a ha z ≤ (a : EReal) := by
  classical
  let ψ : PParabolic.Space n × ℝ → ℝ :=
    fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y
  have hobs : K.indicator (fun _ : PParabolic.Space n × ℝ => a) = ψ := by
    funext y
    by_cases hy : y ∈ K
    · simp [ψ, Set.indicator_of_mem hy]
    · simp [ψ, Set.indicator_of_notMem hy]
  have hraw := PParabolic.Supersolutions.Comparison.pointwiseReduction_indicator_bounds
    p Set.univ isOpen_univ K hK (Set.subset_univ K) a ha
  have hrawAt (y : PParabolic.Space n × ℝ) :
      (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction
          p Set.univ ψ y ∧
        PParabolic.Supersolutions.Comparison.pointwiseReduction
          p Set.univ ψ y ≤ (a : EReal) := by
    simpa only [ψ] using hraw.2 y (Set.mem_univ y)
  have henv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Set.univ isOpen_univ
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ)
  change
    0 ≤ PParabolic.Analysis.Comparison.lowerRegularization Set.univ
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
          (K.indicator (fun _ : PParabolic.Space n × ℝ => a))) z ∧
      PParabolic.Analysis.Comparison.lowerRegularization Set.univ
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
          (K.indicator (fun _ : PParabolic.Space n × ℝ => a))) z ≤
          (a : EReal)
  rw [hobs]
  constructor
  · let ρ : {r : ℝ // 0 < r ∧
        PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ Set.univ} :=
      ⟨1, zero_lt_one, Set.subset_univ _⟩
    refine le_iSup_of_le ρ ?_
    change (0 : EReal) ≤
      ⨅ y : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ y
    apply le_iInf
    intro y
    exact (hrawAt y.val).1
  · exact (henv.2.1 z (Set.mem_univ z)).trans (hrawAt z).2

end PParabolic.Internal.TierD.WholeSpaceCompactBalayageBounds

end
