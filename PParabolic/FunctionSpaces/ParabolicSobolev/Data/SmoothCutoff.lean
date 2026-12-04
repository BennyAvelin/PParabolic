/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener


/-! A smooth spatial cutoff near the closure of a Euclidean ball. -/

public section

open Set Filter
open scoped Topology

namespace Wiener

private theorem isCompact_closure_translated_euclidean_ball {n : ℕ}
    (x : PParabolic.Space n) (r : ℝ) :
    IsCompact (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r})) := by
  let J : PParabolic.HilbertVec n → PParabolic.Space n := PParabolic.HilbertVec.continuousLinearEquivVec n
  have hJ : Continuous J := (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hImage : IsCompact (J '' Metric.closedBall (PParabolic.HilbertVec.ofVec x) r) :=
    (isCompact_closedBall (PParabolic.HilbertVec.ofVec x) r).image hJ
  have hdist (y : PParabolic.Space n) :
      dist (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x) = PParabolic.spatialLength (y - x) := by
    have heq : PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x = PParabolic.HilbertVec.ofVec (y - x) := by
      apply PiLp.ext
      intro i
      rfl
    rw [dist_eq_norm, heq, ← PParabolic.Analysis.spatialLength_eq_norm]
  have hsubset : {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r} ⊆
      J '' Metric.closedBall (PParabolic.HilbertVec.ofVec x) r := by
    intro y hy
    refine ⟨PParabolic.HilbertVec.ofVec y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, hdist]
      exact hy.le
    · change PParabolic.HilbertVec.toVec (PParabolic.HilbertVec.ofVec y) = y
      exact PParabolic.HilbertVec.toVec_ofVec y
  have hclosure : closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ⊆
      J '' Metric.closedBall (PParabolic.HilbertVec.ofVec x) r :=
    closure_minimal hsubset hImage.isClosed
  exact hImage.of_isClosed_subset isClosed_closure hclosure

/-- A smooth, compactly supported function equal to one near the closure of a
Euclidean ball. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_smooth_cutoff_near_ball_closure {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ᶠ y in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r})), χ y = 1) := by
  have hK : IsCompact (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r})) :=
    Wiener.isCompact_closure_translated_euclidean_ball x r
  obtain ⟨χ, hχ, hc, _, _, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_univ (subset_univ _)
  exact ⟨χ, hχ, hc, hχone⟩

end Wiener
