/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.PositiveSmoothExtension
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Local boundedness and uniqueness of positive extensions on continuous compact tests. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
  (F : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U →ₗ[ℝ] ℝ)
  (hF : ∀ f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U, (∀ x, 0 ≤ f.val x) → 0 ≤ F f)

include hF

private theorem abs_continuous_apply_le_of_domination (f g : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (M : ℝ)
    (hbound : ∀ x, |f.val x| ≤ M * g.val x) : |F f| ≤ M * F g := by
  have hplus := hF (M • g + f) (fun x ↦ by
    change 0 ≤ M * g.val x + f.val x
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (hbound x)).1)
  have hminus := hF (M • g - f) (fun x ↦ by
    change 0 ≤ M * g.val x - f.val x
    exact sub_nonneg.mpr (abs_le.mp (hbound x)).2)
  rw [map_add, map_smul, smul_eq_mul] at hplus
  rw [map_sub F, map_smul, smul_eq_mul] at hminus
  exact abs_le.mpr ⟨by linarith only [hplus], by linarith only [hminus]⟩

/-- Every algebraic positive functional on continuous compact tests is locally bounded in the
uniform norm. In particular this applies to the constructed extension and to integration. -/
private theorem exists_continuous_local_norm_bound (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U, tsupport f.val ⊆ K →
      |F f| ≤ C * ‖f.val‖ := by
  obtain ⟨χ, hχ01, hχK⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKU
  let g := PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest χ
  refine ⟨F g, hF g (fun x ↦ (hχ01 x).1), fun f hfK ↦ ?_⟩
  rw [mul_comm]
  apply abs_continuous_apply_le_of_domination F hF f g ‖f.val‖
  intro x
  by_cases hx : x ∈ K
  · change |f.val x| ≤ ‖f.val‖ * χ.val x
    rw [hχK.self_of_nhdsSet x hx, mul_one]
    exact f.val.norm_coe_le_norm x
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h)), abs_zero]
    exact mul_nonneg (norm_nonneg _) (hχ01 x).1

/-- Local uniform convergence implies convergence under any algebraic positive functional. -/
private theorem tendsto_continuousFunctional_of_common_support (hU : IsOpen U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (hfK : tsupport f.val ⊆ K)
    (ψ : ℕ → PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (hψK : ∀ j, tsupport (ψ j).val ⊆ K)
    (hψ : Tendsto (fun j ↦ (ψ j).val) atTop (𝓝 f.val)) :
    Tendsto (fun j ↦ F (ψ j)) atTop (𝓝 (F f)) := by
  obtain ⟨C, _, hbound⟩ := exists_continuous_local_norm_bound F hF hU hK hKU
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hnorm : Tendsto (fun j ↦ ‖(ψ j).val - f.val‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hψ.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ f.val) atTop (𝓝 f.val))).norm
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (g := fun j ↦ C * ‖(ψ j).val - f.val‖) ?_ ?_
  · intro j
    rw [Real.dist_eq, ← map_sub]
    exact hbound (ψ j - f) ((tsupport_sub _ _).trans (union_subset (hψK j) hfK))
  · simpa only [mul_zero] using tendsto_const_nhds.mul hnorm

/-- Any positive continuous-test functional agreeing on the original smooth tests has the
constructed extension values. All approximation and continuity premises are produced internally. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.positive_extension_unique (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
    (hagree : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, F (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ) = T φ)
    (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) : F f = PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f := by
  obtain ⟨K, φ, hK, hKU, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence hU f
  have hlim := Wiener.PotentialTheory.tendsto_continuousFunctional_of_common_support F hF hU
    (hK.union f.property.1) (union_subset hKU f.property.2) f subset_union_right
    (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest (φ j))
    (fun j ↦ (hφK j).trans subset_union_left) hφ
  have hTlim := PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU f hK hKU φ hφK hφ
  exact tendsto_nhds_unique (by simpa only [hagree] using hlim) hTlim

omit hF in
/-- The extension retains the original cutoff constant T(χ), rather than an assumed bound. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.exists_extension_order_zero_bound (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, χ.val x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ.val x = 1) ∧ 0 ≤ T χ ∧
      ∀ f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U, tsupport f.val ⊆ K →
        |PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f| ≤ T χ * ‖f.val‖ := by
  obtain ⟨χ, hχ01, hχK⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKU
  refine ⟨χ, hχ01, hχK, hT χ (fun x ↦ (hχ01 x).1), fun f hfK ↦ ?_⟩
  have hbound := Wiener.PotentialTheory.abs_continuous_apply_le_of_domination (PParabolic.Analysis.Internal.PotentialTheory.extensionLinear T hT hU)
    (PParabolic.Analysis.Internal.PotentialTheory.extensionValue_nonneg T hT hU) f (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest χ) ‖f.val‖ (fun x ↦ by
      change |f.val x| ≤ ‖f.val‖ * χ.val x
      by_cases hx : x ∈ K
      · rw [hχK.self_of_nhdsSet x hx, mul_one]
        exact f.val.norm_coe_le_norm x
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h)), abs_zero]
        exact mul_nonneg (norm_nonneg _) (hχ01 x).1)
  change |PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f| ≤
    ‖f.val‖ * PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest χ) at hbound
  rw [PParabolic.Analysis.Internal.PotentialTheory.extensionValue_smooth] at hbound
  simpa only [mul_comm] using hbound

end Wiener.PotentialTheory
