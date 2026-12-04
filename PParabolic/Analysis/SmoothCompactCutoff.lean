/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import PParabolic.Analysis.Euclidean



/-! Smooth compact cutoffs in finite-dimensional real normed spaces. -/

public section

open Set Filter
open scoped Topology ContDiff Manifold

namespace Wiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth cutoff equal to one near a compact set, with support in any prescribed open
neighborhood. The empty compact set and empty open set are allowed. -/
theorem _root_.PParabolic.Analysis.Internal.exists_smooth_compact_cutoff {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχK, hχL, hχ01⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hK.isClosed hKL (n := ⊤)
  have hsupport : tsupport (χ : E → ℝ) ⊆ L :=
    hL.isClosed.closure_subset_iff.mpr (fun x hx ↦ by
      by_contra hxL
      exact hx (hχL x hxL))
  exact ⟨χ, χ.contMDiff.contDiff, hL.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hLU, hχ01, hχK⟩

end Wiener

namespace PParabolic.Analysis
open Set Filter
open scoped ENNReal NNReal Topology
/-- A compact subset of an open spatial set admits two nested smooth compact
cutoffs, both equal to one near the compact set. -/
theorem exists_nested_spatial_cutoffs {n : ℕ}
    {D K : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ η η' : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ D ∧
      ContDiff ℝ (⊤ : ℕ∞) η' ∧ HasCompactSupport η' ∧ tsupport η' ⊆ D ∧
      (∀ x, η x ∈ Icc 0 1) ∧ (∀ x, η' x ∈ Icc 0 1) ∧
      tsupport η' ⊆ {x | η x = 1} ∧
      (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧ (∀ᶠ x in 𝓝ˢ K, η' x = 1) := by
  obtain ⟨η,hη,hηc,hηD,hη01,hηone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hD hKD
  obtain ⟨V,hV,hKV,hVη⟩ := mem_nhdsSet_iff_exists.mp hηone
  obtain ⟨η',hη',hη'c,hη'V,hη'01,hη'one⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hV hKV
  have hVD : V ⊆ D := by
    intro x hx
    apply hηD
    by_contra hxη
    have hzero : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
    rw [hVη hx] at hzero
    norm_num at hzero
  refine ⟨η,η',hη,hηc,hηD,hη',hη'c,hη'V.trans hVD,
    hη01,hη'01,?_,hηone,hη'one⟩
  intro x hx
  exact hVη (hη'V hx)

/-- A directional derivative of a smooth compactly supported function is
bounded uniformly over space. -/
theorem exists_norm_fderiv_le_of_hasCompactSupport {n : ℕ}
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (w : PParabolic.Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |fderiv ℝ η x w| ≤ C := by
  let d : PParabolic.Space n → ℝ := fun x => fderiv ℝ η x w
  have hdcont : Continuous d := (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport d := hηc.fderiv_apply ℝ w
  obtain ⟨B,hB⟩ := hdcont.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have hBnonneg : 0 ≤ B := by
    have hb := hB (Set.mem_range_self (0 : PParabolic.Space n))
    have hn := norm_nonneg (d 0)
    change ‖d 0‖ ≤ B at hb
    exact le_trans hn hb
  refine ⟨B + 1, by linarith, ?_⟩
  intro x
  have hb := hB (Set.mem_range_self x)
  change ‖d x‖ ≤ B at hb
  have habs : |d x| ≤ B := by simpa only [Real.norm_eq_abs] using hb
  simpa [d] using le_trans habs (by linarith : B ≤ B + 1)
end PParabolic.Analysis
