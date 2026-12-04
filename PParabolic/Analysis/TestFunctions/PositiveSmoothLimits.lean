/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import PParabolic.Analysis.TestFunctions.SmoothDensity
public import Mathlib.Topology.MetricSpace.Cauchy
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Finite scalar limits and independence for common-support smooth approximation. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
  (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
  (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)

include hT

/-- The local norm estimate controls differences on the same compact support. -/
private theorem exists_local_difference_bound (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      tsupport φ.val ⊆ K → tsupport ψ.val ⊆ K →
        dist (T φ) (T ψ) ≤ C * dist (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ) (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF ψ) := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_local_norm_bound T hT hU hK hKU
  refine ⟨C, hC, fun φ ψ hφ hψ ↦ ?_⟩
  rw [Real.dist_eq, ← map_sub, dist_eq_norm, ← map_sub]
  apply hbound
  exact (tsupport_sub φ.val ψ.val).trans (union_subset hφ hψ)

/-- Every smooth common-support sequence converging uniformly has a finite scalar T-limit. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_scalar_limit (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (hφK : ∀ j, tsupport (φ j).val ⊆ K) {f : (PParabolic.Space n × ℝ) →ᵇ ℝ}
    (hφ : Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f)) :
    ∃ l : ℝ, Tendsto (fun j ↦ T (φ j)) atTop (𝓝 l) := by
  obtain ⟨C, hC, hbound⟩ := Wiener.PotentialTheory.exists_local_difference_bound T hT hU hK hKU
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hCp : 0 < C + 1 := by linarith only [hC]
  have hδ : 0 < ε / (C + 1) := div_pos hε hCp
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ.cauchySeq _ hδ
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  calc
    dist (T (φ i)) (T (φ j)) ≤ C * dist (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ i))
        (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) := hbound _ _ (hφK i) (hφK j)
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hN i hi j hj).le hC
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) hδ
    _ = ε := mul_div_cancel₀ ε hCp.ne'

/-- A uniformly null sequence with fixed compact support has null T-values. -/
private theorem tendsto_zero_of_common_support (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (hφK : ∀ j, tsupport (φ j).val ⊆ K)
    (hφ : Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ T (φ j)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_local_norm_bound T hT hU hK hKU
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ by simpa only [Real.norm_eq_abs] using hbound (φ j) (hφK j))
    (by simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hφ.norm)

/-- Two uniformly convergent smooth approximations have asymptotically equal T-values,
even when their compact supports differ. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tendsto_sub_zero_of_common_limit (hU : IsOpen U)
    {K L : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : IsCompact L) (hLU : L ⊆ U) (φ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (hφK : ∀ j, tsupport (φ j).val ⊆ K) (hψL : ∀ j, tsupport (ψ j).val ⊆ L)
    {f : (PParabolic.Space n × ℝ) →ᵇ ℝ}
    (hφ : Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f))
    (hψ : Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (ψ j)) atTop (𝓝 f)) :
    Tendsto (fun j ↦ T (φ j) - T (ψ j)) atTop (𝓝 0) := by
  have hdiff := Wiener.PotentialTheory.tendsto_zero_of_common_support T hT hU (hK.union hL) (union_subset hKU hLU)
    (fun j ↦ φ j - ψ j)
    (fun j ↦ (tsupport_sub _ _).trans (union_subset_union (hφK j) (hψL j)))
    (by simpa only [map_sub, sub_self] using hφ.sub hψ)
  simpa only [map_sub] using hdiff

end Wiener.PotentialTheory
