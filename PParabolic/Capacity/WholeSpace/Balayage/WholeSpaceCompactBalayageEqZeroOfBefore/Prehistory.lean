/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.Explicit.MonotoneTime

/-! Proof that the whole-space compact balayage vanishes before its obstacle. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.WholeSpaceCompactBalayageEqZeroOfBefore

/-- (manuscript, `subsec:capacity-foundations`, `sec:discussion`):
the whole-space compact balayage vanishes at every point no later than the
compact obstacle. Each ball contains a prehistory point where a fixed global
temporal ramp majorant vanishes. -/
theorem whole_space_balayage_eq_zero_before {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ)
    (hz : ∀ y ∈ K, z.2 ≤ y.2) :
    PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z = 0 := by
  classical
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator fun _ => a
  have hψ : ψ = fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y := by
    funext y
    by_cases hy : y ∈ K
    · simp [ψ, Set.indicator_of_mem hy]
    · simp [ψ, Set.indicator_of_notMem hy]
  have hraw : ∀ y : PParabolic.Space n × ℝ,
      (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p univ ψ y := by
    intro y
    rw [hψ]
    exact
      (PParabolic.Supersolutions.Comparison.pointwiseReduction_indicator_bounds
        p univ isOpen_univ K hK (subset_univ K) a ha).2
        y (mem_univ y) |>.1
  unfold PParabolic.GeneralReference.wholeSpaceCompactBalayage
  unfold PParabolic.Analysis.Comparison.lowerRegularization
  apply le_antisymm
  · refine iSup_le fun ρ => ?_
    let ε : ℝ := ρ.1 / 2
    let b₀ : ℝ := z.2 - ε
    let w : PParabolic.Space n × ℝ := (z.1, b₀)
    have hε : 0 < ε := by
      dsimp [ε]
      linarith [ρ.2.1]
    have hερ : ε < ρ.1 := by
      dsimp [ε]
      linarith [ρ.2.1]
    have hb₀ : b₀ < z.2 := by
      dsimp [b₀]
      linarith
    have hball : w ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ.1 := by
      change Real.sqrt
        (PParabolic.spatialLength (w.1 - z.1) ^ 2 + (w.2 - z.2) ^ 2) < ρ.1
      have hspace : PParabolic.spatialLength (w.1 - z.1) = 0 := by
        simp [w, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec]
      have htime : w.2 - z.2 = -ε := by
        simp [w, b₀]
      rw [hspace, htime]
      simpa [Real.sqrt_sq_eq_abs, abs_of_pos hε] using hερ
    let g : PParabolic.Space n × ℝ → EReal :=
      fun y =>
        (PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ z.2 y.2 : EReal)
    obtain ⟨_, _, hrange, hbefore, hafter, hsuper⟩ :=
      PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp_properties
        (n := n) p a b₀ z.2 ha hb₀
    have hmajor : g ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p univ ψ := by
      refine ⟨hsuper, ?_⟩
      intro y _
      constructor
      · change
          (0 : EReal) ≤
            (PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ z.2 y.2 : EReal)
        exact EReal.coe_le_coe_iff.mpr (hrange y.2).1
      · by_cases hy : y ∈ K
        · change ((K.indicator (fun _ => a) y : ℝ) : EReal) ≤
            (PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ z.2 y.2 : EReal)
          rw [Set.indicator_of_mem hy, hafter y.2 (hz y hy)]
        · change ((K.indicator (fun _ => a) y : ℝ) : EReal) ≤
            (PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ z.2 y.2 : EReal)
          rw [Set.indicator_of_notMem hy]
          exact EReal.coe_le_coe_iff.mpr (hrange y.2).1
    have hred_le :
        PParabolic.Supersolutions.Comparison.pointwiseReduction p univ ψ w ≤ 0 := by
      change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p univ ψ,
        v.val w) ≤ 0
      refine iInf_le_of_le ⟨g, hmajor⟩ ?_
      change
        (PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ z.2 w.2 : EReal) ≤ 0
      rw [hbefore w.2 (by simp [w, b₀])]
      exact le_rfl
    have hred :
        PParabolic.Supersolutions.Comparison.pointwiseReduction p univ ψ w = 0 :=
      le_antisymm hred_le (hraw w)
    calc
      PParabolic.Analysis.Internal.Comparison.ballInfimum
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p univ ψ) z ρ ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p univ ψ w :=
          iInf_le_of_le ⟨w, hball⟩ le_rfl
      _ = 0 := hred
  · apply le_iSup_of_le ⟨1, by norm_num, subset_univ _⟩
    apply le_iInf
    intro y
    exact hraw y.1

end PParabolic.Internal.TierD.WholeSpaceCompactBalayageEqZeroOfBefore

end
