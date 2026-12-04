/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.TestCarrier
public import PParabolic.Analysis.TestFunctions.UniformTestCarrier
public import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! The local order-zero bound follows from positivity alone. -/

public section

open Set
open scoped ContDiff Topology

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- Every compact subset of an open set admits a smooth cutoff in its
smooth-test space. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, χ.val x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ.val x = 1) := by
  obtain ⟨χ, hχd, hχc, hχU, hχ01, hχK⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  exact ⟨⟨χ, hχd, hχc, hχU⟩, hχ01, hχK⟩

variable (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
  (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)

include hT

/-- Pointwise domination implies domination of the algebraic functional. -/
private theorem abs_apply_le_of_domination (φ χ : PParabolic.Analysis.smoothTestSubmodule U) (M : ℝ)
    (hbound : ∀ x, |φ.val x| ≤ M * χ.val x) : |T φ| ≤ M * T χ := by
  have hplus := hT (M • χ + φ) (fun x ↦ by
    change 0 ≤ M * χ.val x + φ.val x
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (hbound x)).1)
  have hminus := hT (M • χ - φ) (fun x ↦ by
    change 0 ≤ M * χ.val x - φ.val x
    exact sub_nonneg.mpr (abs_le.mp (hbound x)).2)
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hplus hminus
  exact abs_le.mpr ⟨by linarith only [hplus], by linarith only [hminus]⟩

/-- For tests supported in `K`, a cutoff with values in `[0,1]` gives the
order-zero estimate for any pointwise bound `M`, using only positivity. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_order_zero_bound (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, χ.val x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ.val x = 1) ∧ 0 ≤ T χ ∧
      ∀ (φ : PParabolic.Analysis.smoothTestSubmodule U) (M : ℝ), tsupport φ.val ⊆ K → 0 ≤ M →
        (∀ x, |φ.val x| ≤ M) → |T φ| ≤ M * T χ := by
  obtain ⟨χ, hχ01, hχK⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKU
  refine ⟨χ, hχ01, hχK, hT χ (fun x ↦ (hχ01 x).1), ?_⟩
  intro φ M hφK hM hφ
  apply Wiener.PotentialTheory.abs_apply_le_of_domination T hT φ χ M
  intro x
  by_cases hx : x ∈ K
  · rw [hχK.self_of_nhdsSet x hx, mul_one]
    exact hφ x
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφK h)), abs_zero]
    exact mul_nonneg hM (hχ01 x).1

/-- Local uniform-norm boundedness, with no continuity hypothesis on the algebraic functional. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_local_norm_bound (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, tsupport φ.val ⊆ K →
      |T φ| ≤ C * ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ‖ := by
  obtain ⟨χ, _, _, hχ0, hbound⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_order_zero_bound T hT hU hK hKU
  refine ⟨T χ, hχ0, fun φ hφK ↦ ?_⟩
  rw [mul_comm]
  exact hbound φ _ hφK (norm_nonneg _) (fun x ↦ by
    simpa only [Real.norm_eq_abs, PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF_apply] using
      (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ).norm_coe_le_norm x)

end Wiener.PotentialTheory
