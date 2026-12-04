/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.SmoothCompactCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UniformSpace.HeineCantor


/-! Uniform smooth approximation inside a prescribed compact buffer. -/

public section

open Set Function
open scoped ContDiff Topology

namespace PParabolic.Analysis

/-- A chosen compact exhaustion of an open spacetime set. -/
@[expose] noncomputable def openCompactExhaustion {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    CompactExhaustion {z // z ∈ U} := by
  letI : LocallyCompactSpace {z // z ∈ U} := hU.locallyCompactSpace
  haveI : SigmaCompactSpace {z // z ∈ U} := by infer_instance
  exact CompactExhaustion.choice _

end PParabolic.Analysis

section SmoothApproximationHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Multiplication by a fixed cutoff preserves the uniform approximation error if the cutoff
is one on the support of the function being approximated. -/
theorem _root_.PParabolic.Analysis.Internal.cutoff_mul_sub_le {f g χ : E → ℝ} {ε : ℝ}
    (hχ : ∀ x, χ x ∈ Icc 0 1) (hχf : ∀ x ∈ tsupport f, χ x = 1)
    (hg : ∀ x, |g x - f x| ≤ ε) (x : E) :
    |χ x * g x - f x| ≤ ε := by
  have hmul : χ x * f x = f x := by
    by_cases hx : x ∈ tsupport f
    · rw [hχf x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  calc
    |χ x * g x - f x| = |χ x * (g x - f x)| := by rw [mul_sub, hmul]
    _ = |χ x| * |g x - f x| := abs_mul _ _
    _ ≤ 1 * |g x - f x| :=
      mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2)
        (abs_nonneg _)
    _ ≤ ε := by rw [one_mul]; exact hg x

/-- Uniform approximation with support in a prescribed compact buffer. -/
theorem _root_.PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {L : Set E} (_hL : IsCompact L)
    (hfL : tsupport f ⊆ interior L) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ L ∧
      ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨χ, hχd, hχc, hχL, hχ01, hχf⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hfc isOpen_interior hfL
  obtain ⟨g, hgd, hg⟩ := hfc.uniformContinuous_of_continuous hf |>.exists_contDiff_dist_le hε
  refine ⟨fun x ↦ χ x * g x, hχd.mul hgd, hχc.mul_right,
    (tsupport_mul_subset_left).trans (hχL.trans interior_subset), ?_⟩
  exact PParabolic.Analysis.Internal.cutoff_mul_sub_le hχ01 (fun x hx ↦ hχf.self_of_nhdsSet x hx)
    (fun x ↦ (Real.dist_eq _ _ ▸ hg x).le)

/-- Nonnegative continuous functions admit nonnegative smooth approximations on the same
prescribed compact buffer. No positivity is assumed of a general smooth approximation. -/
theorem _root_.PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) {L : Set E} (_hL : IsCompact L)
    (hfL : tsupport f ⊆ interior L) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ L ∧
      (∀ x, 0 ≤ g x) ∧ ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨χ, hχd, hχc, hχL, hχ01, hχf⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hfc isOpen_interior hfL
  obtain ⟨g, hgd, hg⟩ :=
    hfc.uniformContinuous_of_continuous hf |>.exists_contDiff_dist_le (half_pos hε)
  have hgerr (x : E) : |g x - f x| ≤ ε / 2 := (Real.dist_eq _ _ ▸ hg x).le
  refine ⟨fun x ↦ χ x * (g x + ε / 2), hχd.mul (hgd.add contDiff_const),
    hχc.mul_right, (tsupport_mul_subset_left).trans (hχL.trans interior_subset), ?_, ?_⟩
  · intro x
    have := (abs_le.mp (hgerr x)).1
    exact mul_nonneg (hχ01 x).1 (by linarith only [this, hf0 x])
  · apply PParabolic.Analysis.Internal.cutoff_mul_sub_le hχ01 (fun x hx ↦ hχf.self_of_nhdsSet x hx)
    intro x
    calc
      |g x + ε / 2 - f x| = |(g x - f x) + ε / 2| := by congr 1; ring
      _ ≤ |g x - f x| + |ε / 2| := abs_add_le _ _
      _ ≤ ε := by rw [abs_of_pos (half_pos hε)]; linarith only [hgerr x]

end SmoothApproximationHelpers

/-- Continuous data on a neighborhood
of a compact set admit a compactly supported smooth approximation with a compact support buffer. -/
theorem _root_.PParabolic.Analysis.Internal.exists_contDiff_compactSupport_uniform_approx_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U S : Set E} (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) (v : E → ℝ) (hv : ContinuousOn v U)
    {η : ℝ} (hη : 0 < η) :
    ∃ (vTilde : E → ℝ) (L : Set E),
      ContDiff ℝ ∞ vTilde ∧ HasCompactSupport vTilde ∧ IsCompact L ∧
      tsupport vTilde ⊆ L ∧ ∀ z ∈ S, |vTilde z - v z| < η / 2 := by
  classical
  obtain ⟨χ, hχd, hχc, hχU, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hS hU hSU
  let vExt : E → ℝ := fun z => if hz : z ∈ U then v z else 0
  let f : E → ℝ := fun z => χ z * vExt z
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ U
    · have hvz : ContinuousAt v z := (hv z hz).continuousAt (hU.mem_nhds hz)
      have hvExt : vExt =ᶠ[𝓝 z] v := by
        filter_upwards [hU.mem_nhds hz] with y hy
        simp [vExt, hy]
      have hvExtAt : ContinuousAt vExt z := hvz.congr_of_eventuallyEq hvExt
      exact hχd.continuous.continuousAt.mul hvExtAt
    · have hzχ : z ∉ tsupport χ := fun hz' => hz (hχU hz')
      have hχzero : χ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hzχ] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfzero : f =ᶠ[𝓝 z] 0 := by
        filter_upwards [hχzero] with y hy
        simp [f, hy]
      exact continuousAt_const.congr_of_eventuallyEq hfzero
  have hfc : HasCompactSupport f := by
    change HasCompactSupport (χ * vExt)
    exact hχc.mul_right
  obtain ⟨L, hL, hSL, _hLuniv⟩ :=
    exists_compact_between hfc.isCompact isOpen_univ (subset_univ (tsupport f))
  have hfL : tsupport f ⊆ interior L := hSL
  obtain ⟨vTilde, hvTilded, hvTildec, hvTildeL, hvTildeerr⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact
      hf hfc hL hfL (by linarith : 0 < η / 4)
  refine ⟨vTilde, L, hvTilded, hvTildec, hL, hvTildeL, ?_⟩
  intro z hz
  have hχz : χ z = 1 := hχone.self_of_nhdsSet z hz
  have hfz : f z = v z := by simp [f, vExt, hSU hz, hχz]
  have hηquarter : η / 4 < η / 2 := by linarith
  calc
    |vTilde z - v z| = |vTilde z - f z| := by rw [hfz]
    _ ≤ η / 4 := hvTildeerr z
    _ < η / 2 := hηquarter

