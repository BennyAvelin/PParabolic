/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.UniformTestCarrier
public import PParabolic.Analysis.SmoothCompactApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Common-support smooth approximation on the exact ambient and intrinsic test carriers. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction CompactlySupported

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- Uniform smooth approximation on an arbitrary prescribed compact buffer. -/
private theorem exists_smoothTest_norm_approximation (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfK : tsupport f.val ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : PParabolic.Analysis.smoothTestSubmodule U, tsupport φ.val ⊆ K ∧
      ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ - f.val‖ ≤ ε := by
  obtain ⟨φ, hφd, hφc, hφK, hφerr⟩ := PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact
    f.val.continuous f.property.1 hK hfK hε
  refine ⟨⟨φ, hφd, hφc, hφK.trans hKU⟩, hφK, ?_⟩
  exact (BoundedContinuousFunction.norm_le hε.le).2 (fun x ↦ by
    change ‖φ x - f.val x‖ ≤ ε
    rw [Real.norm_eq_abs]
    exact hφerr x)

/-- Nonnegative approximation with the same uniform norm and prescribed support. -/
private theorem exists_nonneg_smoothTest_norm_approximation (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    (hf0 : ∀ x, 0 ≤ f.val x) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hfK : tsupport f.val ⊆ interior K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : PParabolic.Analysis.smoothTestSubmodule U, tsupport φ.val ⊆ K ∧
      (∀ x, 0 ≤ φ.val x) ∧ ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ - f.val‖ ≤ ε := by
  obtain ⟨φ, hφd, hφc, hφK, hφ0, hφerr⟩ := PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact
    f.val.continuous f.property.1 hf0 hK hfK hε
  refine ⟨⟨φ, hφd, hφc, hφK.trans hKU⟩, hφK, hφ0, ?_⟩
  exact (BoundedContinuousFunction.norm_le hε.le).2 (fun x ↦ by
    change ‖φ x - f.val x‖ ≤ ε
    rw [Real.norm_eq_abs]
    exact hφerr x)

/-- Approximation sequences in any prescribed compact buffer. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_sequence_in_compact (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfK : tsupport f.val ⊆ interior K) :
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U, (∀ j, tsupport (φ j).val ⊆ K) ∧
      Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val) := by
  have hε (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  choose φ hφK hφerr using
    fun j ↦ Wiener.PotentialTheory.exists_smoothTest_norm_approximation f hK hKU hfK (hε j)
  refine ⟨φ, hφK, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hφerr
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Nonnegative approximation sequences in any prescribed compact buffer. -/
private theorem exists_nonneg_sequence_in_compact (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    (hf0 : ∀ x, 0 ≤ f.val x) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hfK : tsupport f.val ⊆ interior K) :
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U, (∀ j, tsupport (φ j).val ⊆ K) ∧
      (∀ j x, 0 ≤ (φ j).val x) ∧
      Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val) := by
  have hε (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  choose φ hφK hφ0 hφerr using
    fun j ↦ exists_nonneg_smoothTest_norm_approximation f hf0 hK hKU hfK (hε j)
  refine ⟨φ, hφK, hφ0, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hφerr
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Every compact continuous test has a smooth approximating sequence supported in one compact
subset of U. The convergence is in the genuine ambient uniform norm. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence (hU : IsOpen U) (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    ∃ (K : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U),
      IsCompact K ∧ K ⊆ U ∧ (∀ j, tsupport (φ j).val ⊆ K) ∧
      Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val) := by
  obtain ⟨K, hK, hfK, hKU⟩ := exists_compact_between f.property.1 hU f.property.2
  obtain ⟨φ, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_sequence_in_compact f hK hKU hfK
  exact ⟨K, φ, hK, hKU, hφK, hφ⟩

/-- Common-support approximation can be chosen nonnegative for every nonnegative test. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_nonneg_common_support_sequence (hU : IsOpen U) (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    (hf0 : ∀ x, 0 ≤ f.val x) :
    ∃ (K : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U),
      IsCompact K ∧ K ⊆ U ∧ (∀ j, tsupport (φ j).val ⊆ K) ∧
      (∀ j x, 0 ≤ (φ j).val x) ∧
      Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val) := by
  obtain ⟨K, hK, hfK, hKU⟩ := exists_compact_between f.property.1 hU f.property.2
  obtain ⟨φ, hφK, hφ0, hφ⟩ := Wiener.PotentialTheory.exists_nonneg_sequence_in_compact f hf0 hK hKU hfK
  exact ⟨K, φ, hK, hKU, hφK, hφ0, hφ⟩

end Wiener.PotentialTheory
