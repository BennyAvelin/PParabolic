/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Defs
import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.Topology.TietzeExtension

namespace Wiener
end Wiener

/-! Smooth uniform approximation of continuous functions on compact subsets of space-time, used in the proof of `lem:r-data`. -/

public section

namespace Wiener

/-- A continuous function on a compact subset of space-time is uniformly approximated there by
functions smooth on all of space-time. Continuous extension and mollification give the first step
of the proof of `lem:r-data`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_smooth_uniform_approximation_on_compact_set
    {n : ℕ} (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (f : C(K, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ z : K, |G z - f z| < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f
  obtain ⟨G, _L, hG, -, -, -, hApprox⟩ :=
    PParabolic.Analysis.Internal.exists_contDiff_compactSupport_uniform_approx_on_compact
      isOpen_univ hK (Set.subset_univ K) g g.continuous.continuousOn (mul_pos two_pos hε)
  refine ⟨G, hG, fun z => ?_⟩
  have hz : g z = f z := congrArg (fun k : C(K, ℝ) => k z) hg
  rw [← hz]
  have hErr := hApprox z z.property
  linarith only [hErr]

end Wiener
