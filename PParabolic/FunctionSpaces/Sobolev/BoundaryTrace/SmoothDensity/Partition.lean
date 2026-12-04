/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Finite compact smooth localization subordinate to bounded open patches. -/
public section
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace Wiener.BoundaryTrace

/-- A finite bounded open cover of a compact set has actual compact smooth weights. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_smooth_partition {n : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (U : ι → Set (PParabolic.Space n))
    (ho : ∀ i, IsOpen (U i)) (hb : ∀ i, Bornology.IsBounded (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ χ : ι → PParabolic.Space n → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ i)) ∧
      (∀ i, HasCompactSupport (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
      (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧ (∀ x ∈ K, ∑ i, χ i x = 1) := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, PParabolic.Space n)) hK.isClosed U ho hcover
  refine ⟨fun i => f i, (fun i => (f i).contMDiff.contDiff), ?_, hf, ?_, ?_⟩
  · intro i
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, (hb i).subset (hf i)⟩
  · exact fun i x => ⟨f.nonneg i x, f.le_one i x⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hx

end Wiener.BoundaryTrace
