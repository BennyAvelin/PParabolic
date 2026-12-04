/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Majorants

/-! Superparabolicity of continuous nondecreasing time profiles.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Supersolutions.Comparison

/-- every continuous
nondecreasing time profile gives a whole-space superparabolic function.-/
theorem isSuperparabolic_of_continuous_monotone_time {n : ℕ} (p : PParabolic.Exponent)
    (g : ℝ → ℝ) (hg : Continuous g) (hmono : Monotone g) :
    PParabolic.IsSuperparabolic p univ (fun z : PParabolic.Space n × ℝ => (g z.2 : EReal)) := by
  have hcont : Continuous (fun z : PParabolic.Space n × ℝ => (g z.2 : EReal)) :=
    continuous_coe_real_ereal.comp (hg.comp continuous_snd)
  refine ⟨hcont.continuousOn.lowerSemicontinuousOn, ?_, ?_, ?_⟩
  · intro z _
    exact EReal.coe_ne_bot _
  · intro z _
    apply subset_closure
    exact ⟨mem_univ z, EReal.coe_ne_top _⟩
  · intro a b s t hab hst _hcl h hh hp hbd z hz
    have hstz : s < z.2 := hz.2.1
    have hzt : z.2 < t := hz.2.2
    have hupper : ∀ τ', z.2 < τ' → τ' < t → h z ≤ g τ' := by
      intro τ' hττ' hτ't
      have hsτ' : s < τ' := hstz.trans hττ'
      have hbox :
          PParabolic.Analysis.Comparison.comparisonBox a b s τ' ⊆
            PParabolic.Analysis.Comparison.comparisonBox a b s t := by
        intro y hy
        exact ⟨hy.1, hy.2.1, hy.2.2.trans hτ't⟩
      have hboxClosure := closure_mono hbox
      have hboundary :
          PParabolic.Analysis.Comparison.comparisonBoundary a b s τ' ⊆
            PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
        intro y hy
        change y ∈
          (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s}) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s τ') at hy
        change y ∈
          (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s}) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t)
        rcases hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr ⟨hy.1, ⟨hy.2.1, hy.2.2.trans hτ't.le⟩⟩
      have hboundaryBound :
          ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s τ',
            h y ≤ g τ' := by
        intro y hy
        have hyOld : (h y : EReal) ≤ (g y.2 : EReal) := hbd y (hboundary hy)
        have hyTime : y.2 ≤ τ' := by
          change y ∈
            (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s}) ∪
              (frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s τ') at hy
          rcases hy with hy | hy
          · have hyEq : y.2 = s := Set.mem_singleton_iff.mp hy.2
            rw [hyEq]
            exact hsτ'.le
          · exact hy.2.2
        exact (EReal.coe_le_coe_iff.mp hyOld).trans (hmono hyTime)
      have hp' := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open
        p (PParabolic.Analysis.Comparison.comparisonBox a b s t)
        (PParabolic.Analysis.Comparison.comparisonBox a b s τ') hbox h hp
      have hcmp :=
        PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant
          p a b s τ' (g τ') hsτ' h (hh.mono hboxClosure) hp' hboundaryBound
      exact hcmp z ⟨hz.1, hz.2.1, hττ'⟩
    apply EReal.coe_le_coe_iff.mpr
    by_contra hnot
    have hgap : 0 < h z - g z.2 := sub_pos.mpr (lt_of_not_ge hnot)
    let ε := (h z - g z.2) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      exact half_pos hgap
    have hnear : ∀ᶠ r in 𝓝 (z.2), g r < g z.2 + ε :=
      hg.continuousAt.eventually (Iio_mem_nhds (by linarith only [hε]))
    obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp hnear
    have hztop : z.2 < min t (z.2 + δ) :=
      lt_min hzt (lt_add_of_pos_right _ hδ)
    obtain ⟨τ', hττ', hτ'top⟩ := exists_between hztop
    have hτ't : τ' < t := lt_of_lt_of_le hτ'top (min_le_left _ _)
    have hτ'delta : τ' < z.2 + δ := hτ'top.trans_le (min_le_right _ _)
    have hdist : dist τ' z.2 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hττ')]
      linarith only [hτ'delta]
    have hval : g τ' < g z.2 + ε := hδnear hdist
    have hcomp := hupper τ' hττ' hτ't
    dsimp [ε] at hval
    linarith only [hgap, hval, hcomp]

/-- the fixed affine
interpolation from zero to `a`, clipped at its endpoint values.-/
@[expose] def clippedAffineTimeRamp (a b₀ b₁ : ℝ) (t : ℝ) : ℝ :=
  a * max 0 (min 1 ((t - b₀) / (b₁ - b₀)))

/-- for positive `a`
and `b₀ < b₁`, the fixed clipped affine ramp has range `[0,a]`, the required
endpoint values, and a whole-space comparison property.-/
theorem clippedAffineTimeRamp_properties {n : ℕ} (p : PParabolic.Exponent)
    (a b₀ b₁ : ℝ) (ha : 0 < a) (hb : b₀ < b₁) :
    Continuous (clippedAffineTimeRamp a b₀ b₁) ∧
      Monotone (clippedAffineTimeRamp a b₀ b₁) ∧
      (∀ t : ℝ, 0 ≤ clippedAffineTimeRamp a b₀ b₁ t ∧ clippedAffineTimeRamp a b₀ b₁ t ≤ a) ∧
      (∀ t : ℝ, t ≤ b₀ → clippedAffineTimeRamp a b₀ b₁ t = 0) ∧
      (∀ t : ℝ, b₁ ≤ t → clippedAffineTimeRamp a b₀ b₁ t = a) ∧
      PParabolic.IsSuperparabolic p univ
        (fun z : PParabolic.Space n × ℝ => (clippedAffineTimeRamp a b₀ b₁ z.2 : EReal)) := by
  have hden : 0 < b₁ - b₀ := sub_pos.mpr hb
  have hquot : Continuous (fun t : ℝ => (t - b₀) / (b₁ - b₀)) := by
    exact (continuous_id.sub (continuous_const : Continuous fun _ : ℝ => b₀)).div_const
      (b₁ - b₀)
  have hclip : Continuous (fun t : ℝ => max 0 (min 1 ((t - b₀) / (b₁ - b₀)))) :=
    continuous_const.max (continuous_const.min hquot)
  have hcont : Continuous (clippedAffineTimeRamp a b₀ b₁) := by
    exact continuous_const.mul hclip
  have hmono : Monotone (clippedAffineTimeRamp a b₀ b₁) := by
    intro x y hxy
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply max_le_max_left
    apply min_le_min_left
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy b₀) hden.le
  have hbounds : ∀ t : ℝ, 0 ≤ clippedAffineTimeRamp a b₀ b₁ t ∧ clippedAffineTimeRamp a b₀ b₁ t ≤ a := by
    intro t
    constructor
    · exact mul_nonneg ha.le (le_max_left _ _)
    · calc
        clippedAffineTimeRamp a b₀ b₁ t ≤ a * 1 :=
          mul_le_mul_of_nonneg_left
            (max_le (by norm_num) (min_le_left _ _)) ha.le
        _ = a := mul_one a
  have hbefore : ∀ t : ℝ, t ≤ b₀ → clippedAffineTimeRamp a b₀ b₁ t = 0 := by
    intro t ht
    have hnum : t - b₀ ≤ 0 := sub_nonpos.mpr ht
    have hq : (t - b₀) / (b₁ - b₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have hq1 : (t - b₀) / (b₁ - b₀) ≤ 1 := hq.trans (by norm_num)
    simp [clippedAffineTimeRamp, min_eq_right hq1, max_eq_left hq]
  have hafter : ∀ t : ℝ, b₁ ≤ t → clippedAffineTimeRamp a b₀ b₁ t = a := by
    intro t ht
    have hnum : b₁ - b₀ ≤ t - b₀ := sub_le_sub_right ht b₀
    have hq : 1 ≤ (t - b₀) / (b₁ - b₀) := by
      calc
        1 = (b₁ - b₀) / (b₁ - b₀) := (div_self hden.ne').symm
        _ ≤ (t - b₀) / (b₁ - b₀) := div_le_div_of_nonneg_right hnum hden.le
    simp [clippedAffineTimeRamp, min_eq_left hq]
  exact ⟨hcont, hmono, hbounds, hbefore, hafter,
    PParabolic.Supersolutions.Comparison.isSuperparabolic_of_continuous_monotone_time p
      (clippedAffineTimeRamp a b₀ b₁) hcont hmono⟩

end PParabolic.Supersolutions.Comparison
