/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.EllipticCapacity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier

/-! Smooth cutoffs admissible for elliptic capacity and their finite gradient energy. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

/-- (manuscript, `def:elliptic-capacity`): A smooth compactly supported
cutoff equal to at least one on a compact subset of an arbitrary open set. -/
theorem exists_ellipticCapacity_admissible_smoothCutoff {n : ℕ} (p : Exponent) (_hp : 2 < p.val)
    (G : Set (Space n)) (hG : IsOpen G)
    (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    ∃ φ : Space n → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ G ∧ ∀ x ∈ H, 1 ≤ φ x := by
  classical
  let bump : H → Space n → ℝ := fun x =>
    Classical.choose (exists_contDiff_tsupport_subset (s := G) (x := x.1)
      (n := ⊤) (hG.mem_nhds (hHG x.2)))
  have hbump (x : H) :
      tsupport (bump x) ⊆ G ∧ HasCompactSupport (bump x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (bump x) ∧
        Set.range (bump x) ⊆ Set.Icc (0 : ℝ) 1 ∧ bump x x.1 = 1 := by
    exact Classical.choose_spec (exists_contDiff_tsupport_subset (s := G) (x := x.1)
      (n := ⊤) (hG.mem_nhds (hHG x.2)))
  let U : H → Set (Space n) := fun x => {y | (1 / 2 : ℝ) < bump x y}
  have hUopen (x : H) : IsOpen (U x) := by
    exact isOpen_lt continuous_const (hbump x).2.2.1.continuous
  obtain ⟨t, ht⟩ := hH.elim_finite_subcover U hUopen (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, by
      change (1 / 2 : ℝ) < bump ⟨y, hy⟩ y
      rw [(hbump ⟨y, hy⟩).2.2.2.2]
      norm_num⟩)
  let φ : Space n → ℝ := fun y => ∑ x ∈ t, (2 : ℝ) • bump x y
  have hφsmooth : ContDiff ℝ (∞ : ℕ∞ω) φ := by
    apply ContDiff.sum
    intro x hx
    exact ((hbump x).2.2.1).const_smul (2 : ℝ)
  have hscaled (x : H) : HasCompactSupport (fun y => (2 : ℝ) • bump x y) := by
    simpa only [Function.comp_def] using
      (hbump x).2.1.comp_left (g := fun z : ℝ => (2 : ℝ) • z) (by simp)
  have hφcompact : HasCompactSupport φ := by
    have hs : HasCompactSupport (∑ x ∈ t, fun y => (2 : ℝ) • bump x y) :=
      HasCompactSupport.finset_sum (s := t) (f := fun x y => (2 : ℝ) • bump x y)
        (fun x _ => hscaled x)
    change HasCompactSupport (fun y => ∑ x ∈ t, (2 : ℝ) • bump x y)
    have heq : (fun y => ∑ x ∈ t, (2 : ℝ) • bump x y) =
        (∑ x ∈ t, fun y => (2 : ℝ) • bump x y) := by
      funext y
      simp only [Finset.sum_apply]
    rw [heq]
    exact hs
  have hφsupport : tsupport φ ⊆ G := by
    let S : Set (Space n) := ⋃ x ∈ t, tsupport (bump x)
    have hterm : ∀ y, φ y ≠ 0 → y ∈ S := by
      intro y hy
      by_contra hyU
      apply hy
      simp only [φ]
      apply Finset.sum_eq_zero
      intro x hx
      have hnot : y ∉ tsupport (bump x) := by
        intro hxy
        apply hyU
        dsimp [S]
        exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hxy⟩⟩
      simp only [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    have hclosed : IsClosed S := by
      dsimp [S]
      exact isClosed_biUnion_finset (fun x _ => isClosed_tsupport _)
    have hclosure : tsupport φ ⊆ S := by
      rw [tsupport]
      exact closure_minimal hterm hclosed
    exact hclosure.trans (by
      intro y hy
      rcases mem_iUnion.mp hy with ⟨x, hx⟩
      rcases mem_iUnion.mp hx with ⟨_, hyx⟩
      exact (hbump x).1 hyx)
  refine ⟨φ, hφsmooth, hφcompact, hφsupport, ?_⟩
  intro y hy
  rcases mem_iUnion.mp (ht hy) with ⟨x, hx⟩
  rcases mem_iUnion.mp hx with ⟨hxt, hyx⟩
  change (1 / 2 : ℝ) < bump x y at hyx
  have hsum : (2 : ℝ) • bump x y ≤ φ y := by
    change (2 : ℝ) • bump x y ≤ ∑ z ∈ t, (2 : ℝ) • bump z y
    exact Finset.single_le_sum
      (fun z hz => smul_nonneg (by norm_num) ((hbump z).2.2.2.1 ⟨y, rfl⟩).1)
      hxt
  have hlarge : (1 : ℝ) < (2 : ℝ) • bump x y := by
    calc
      1 = (2 : ℝ) * (1 / 2) := by norm_num
      _ < 2 * bump x y := mul_lt_mul_of_pos_left hyx (by norm_num)
  exact le_of_lt (lt_of_lt_of_le hlarge hsum)

/-- The fixed smooth cutoff has a genuine continuous compactly supported
HilbertVec spatial gradient, with finite ENNReal p-energy on the open set. -/
theorem ellipticCapacity_cutoff_lintegral_gradient_rpow_lt_top {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (G : Set (Space n)) (hG : IsOpen G)
    (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    ∃ φ : Space n → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ G ∧ (∀ x ∈ H, 1 ≤ φ x) ∧
        Continuous (FunctionSpaces.smoothSpatialGradient φ) ∧
        HasCompactSupport (FunctionSpaces.smoothSpatialGradient φ) ∧
        ∫⁻ x in G, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val < ⊤ := by
  obtain ⟨φ, hφ, hcφ, hsφ, hφH⟩ :=
    exists_ellipticCapacity_admissible_smoothCutoff p hp G hG H hH hHG
  have hφC1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgradC : Continuous (FunctionSpaces.smoothSpatialGradient φ) :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hφC1
  have hgradCompact : HasCompactSupport (FunctionSpaces.smoothSpatialGradient φ) :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ
  have hgradMem : MemLp (FunctionSpaces.smoothSpatialGradient φ) p.q (volume.restrict G) :=
    FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hcφ
  have hnorm' : eLpNorm' (FunctionSpaces.smoothSpatialGradient φ) p.val
      (volume.restrict G) < ⊤ := by
    rw [← p.q_toReal, ← eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne hgradMem.aestronglyMeasurable]
    exact hgradMem.eLpNorm_lt_top
  have hlin :
      (∫⁻ x in G, ‖FunctionSpaces.smoothSpatialGradient φ x‖ₑ ^ p.val) =
        eLpNorm' (FunctionSpaces.smoothSpatialGradient φ) p.val
          (volume.restrict G) ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have henergy :
      ∫⁻ x in G, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val < ⊤ := by
    rw [show (fun x => ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val) =
        (fun x => ‖FunctionSpaces.smoothSpatialGradient φ x‖ₑ ^ p.val) by
          funext x
          simp]
    rw [hlin]
    exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hnorm'.ne
  exact ⟨φ, hφ, hcφ, hsφ, hφH, hgradC, hgradCompact, henergy⟩

end PParabolic.GeneralReference

end
