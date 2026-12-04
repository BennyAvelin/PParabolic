/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.BochnerFoundations
end Wiener.BochnerFoundations

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

/-- Repair one measurable null cover and lift through the actual subspace equivalence. -/
private theorem repaired_lift {α X Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure α) (S : Submodule ℝ X) (_hS : IsClosed (S : Set X))
    (e : Y ≃L[ℝ] S) (g : α → X) (hg : StronglyMeasurable g)
    (hvalues : ∀ᵐ t ∂μ, g t ∈ S) :
    ∃ N : Set α, MeasurableSet N ∧ μ N = 0 ∧
      ∃ f : α → Y, StronglyMeasurable f ∧
        (∀ t ∉ N, (e (f t) : X) = g t) ∧ (∀ t ∈ N, f t = 0) := by
  classical
  let N : Set α := toMeasurable μ {t | g t ∉ S}
  have hN : MeasurableSet N := measurableSet_toMeasurable μ _
  have hNzero : μ N = 0 := by
    rw [show N = toMeasurable μ {t | g t ∉ S} from rfl, measure_toMeasurable]
    exact ae_iff.1 hvalues
  let g₀ : α → X := N.piecewise (fun _ => 0) g
  have hg₀ : StronglyMeasurable g₀ := stronglyMeasurable_const.piecewise hN hg
  have hmem (t : α) : g₀ t ∈ S := by
    by_cases ht : t ∈ N
    · simpa only [g₀, Set.piecewise_eq_of_mem N _ _ ht] using S.zero_mem
    · have ht' : g t ∈ S := by
        by_contra h
        exact ht (subset_toMeasurable μ {t | g t ∉ S} h)
      simpa only [g₀, Set.piecewise_eq_of_notMem N _ _ ht] using ht'
  let gS : α → S := fun t => ⟨g₀ t, hmem t⟩
  have hgS : StronglyMeasurable gS := by
    exact (Embedding.comp_stronglyMeasurable_iff
      (g := (Subtype.val : S → X)) Topology.IsEmbedding.subtypeVal).1 hg₀
  let f : α → Y := fun t => e.symm (gS t)
  have hf : StronglyMeasurable f := e.symm.continuous.comp_stronglyMeasurable hgS
  have hef (t : α) : (e (f t) : X) = g₀ t := by
    change (e (e.symm (gS t)) : X) = g₀ t
    rw [e.apply_symm_apply]
  refine ⟨N, hN, hNzero, f, hf, ?_, ?_⟩
  · intro t ht
    rw [hef]
    exact Set.piecewise_eq_of_notMem N _ _ ht
  · intro t ht
    apply e.injective
    apply Subtype.ext
    rw [hef, map_zero]
    exact Set.piecewise_eq_of_mem N _ _ ht

/-- Finite atomwise replacements give the source nearest-subspace error and convergence. -/
private theorem simple_profiles {α X Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure α) (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (e : Y ≃L[ℝ] S) (g : α → X) (hg : StronglyMeasurable g)
    (hvalues : ∀ᵐ t ∂μ, g t ∈ S) :
    ∃ N : Set α, MeasurableSet N ∧ μ N = 0 ∧
      ∃ f : α → Y, StronglyMeasurable f ∧
        (∀ t ∉ N, (e (f t) : X) = g t) ∧ (∀ t ∈ N, f t = 0) ∧
        ∃ s : ℕ → SimpleFunc α X, ∃ r : ℕ → SimpleFunc α Y,
          (∀ t, Tendsto (fun j => s j t) atTop (𝓝 (e (f t) : X))) ∧
          (∀ j t, ‖s j t-(e (r j t) : X)‖ ≤
            2*Metric.infDist (s j t) (S : Set X)+1/((j : ℝ)+1)) ∧
          (∀ j t, ‖(e (r j t) : X)-(e (f t) : X)‖ ≤
            3*‖s j t-(e (f t) : X)‖+1/((j : ℝ)+1)) ∧
          (∀ j t v, s j t = s j v → r j t = r j v) ∧
          (∀ t, Tendsto (fun j => r j t) atTop (𝓝 (f t))) := by
  classical
  obtain ⟨N, hN, hNzero, f, hf, hoff, hon⟩ := repaired_lift μ S hS e g hg hvalues
  have hEF : StronglyMeasurable (fun t => (e (f t) : X)) :=
    continuous_subtype_val.comp_stronglyMeasurable (e.continuous.comp_stronglyMeasurable hf)
  let s : ℕ → SimpleFunc α X := hEF.approx
  have hs (t : α) : Tendsto (fun j => s j t) atTop (𝓝 (e (f t) : X)) := hEF.tendsto_approx t
  have hpositive (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := one_div_pos.mpr (by positivity)
  have hex (j : ℕ) (a : X) : ∃ z : X, z ∈ S ∧
      dist a z < Metric.infDist a (S : Set X) + 1 / ((j : ℝ) + 1) := by
    exact (Metric.infDist_lt_iff (show (S : Set X).Nonempty from ⟨0, S.zero_mem⟩)).1
      (lt_add_of_pos_right _ (hpositive j))
  choose z hz hnear using hex
  let pick : ℕ → X → Y := fun j a => e.symm ⟨z j a, hz j a⟩
  let r : ℕ → SimpleFunc α Y := fun j => (s j).map (pick j)
  have hr (j : ℕ) (t : α) : (e (r j t) : X) = z j (s j t) := by
    change (e (e.symm ⟨z j (s j t), hz j (s j t)⟩) : X) = _
    rw [e.apply_symm_apply]
  have hdist (j : ℕ) (t : α) : ‖s j t - (e (r j t) : X)‖ ≤
      2 * Metric.infDist (s j t) (S : Set X) + 1 / ((j : ℝ) + 1) := by
    rw [hr, ← dist_eq_norm]
    have hnonneg := Metric.infDist_nonneg (x := s j t) (s := (S : Set X))
    exact (hnear j (s j t)).le.trans (by linarith only [hnonneg])
  have herr (j : ℕ) (t : α) : ‖(e (r j t) : X) - (e (f t) : X)‖ ≤
      3 * ‖s j t - (e (f t) : X)‖ + 1 / ((j : ℝ) + 1) := by
    have hinf : Metric.infDist (s j t) (S : Set X) ≤ ‖s j t - (e (f t) : X)‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (e (f t)).property
    have htri := norm_sub_le_norm_sub_add_norm_sub (e (r j t) : X) (s j t) (e (f t) : X)
    rw [norm_sub_rev (e (r j t) : X) (s j t)] at htri
    linarith only [htri, hdist j t, hinf]
  have hlimit (t : α) : Tendsto (fun j => r j t) atTop (𝓝 (f t)) := by
    have hsNorm := (tendsto_iff_norm_sub_tendsto_zero.1 (hs t))
    have hepsilon : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hright : Tendsto (fun j => 3 * ‖s j t - (e (f t) : X)‖ + 1 / ((j : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using (hsNorm.const_mul 3).add hepsilon
    have hambient : Tendsto (fun j => (e (r j t) : X)) atTop (𝓝 (e (f t) : X)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      exact squeeze_zero (fun j => norm_nonneg _) (fun j => herr j t) hright
    have hsub : Tendsto (fun j => e (r j t)) atTop (𝓝 (e (f t))) :=
      tendsto_subtype_rng.2 hambient
    have hy := (e.symm.continuous.tendsto (e (f t))).comp hsub
    simpa only [Function.comp_def, e.symm_apply_apply] using hy
  refine ⟨N, hN, hNzero, f, hf, hoff, hon, s, r, hs, hdist, herr, ?_, hlimit⟩
  intro j t v heq
  change pick j (s j t) = pick j (s j v)
  rw [heq]

/-- One strongly measurable subspace profile preserves every source Lq bound with the same constant. -/
theorem _root_.PParabolic.Analysis.Internal.BochnerFoundations.exists_closedSubspace_profile {α X Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure α) (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (e : Y ≃L[ℝ] S) (g : α → X) (hg : StronglyMeasurable g)
    (hvalues : ∀ᵐ t ∂μ, g t ∈ S) :
    ∃ f : α → Y, StronglyMeasurable f ∧ (fun t => (e (f t) : X)) =ᵐ[μ] g ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ → ∀ C : ℝ,
        (∀ y : Y, ‖y‖ ≤ C*‖(e y : X)‖) → MemLp g q μ →
          MemLp f q μ ∧ lpNorm f q μ ≤ C*lpNorm g q μ := by
  classical
  obtain ⟨N, _hN, hNzero, f, hf, hoff, _hon, _s, _r, _hs, _hdist, _herr, _hatom, _hlimit⟩ :=
    Wiener.BochnerFoundations.simple_profiles μ S hS e g hg hvalues
  have hnot : ∀ᵐ t ∂μ, t ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hNzero
  have hAE : (fun t => (e (f t) : X)) =ᵐ[μ] g := by
    filter_upwards [hnot] with t ht
    exact hoff t ht
  refine ⟨f, hf, hAE, ?_⟩
  intro q _inst _hq C hC hgLp
  by_cases hCnonneg : 0 ≤ C
  · have hbound : ∀ᵐ t ∂μ, ‖f t‖ ≤ C * ‖g t‖ := by
      filter_upwards [hAE] with t ht
      rw [← ht]
      exact hC (f t)
    have hbudget : MemLp (fun t => C * ‖g t‖) q μ := hgLp.norm.const_mul C
    have hmem : MemLp f q μ := hbudget.of_le hf.aestronglyMeasurable
      (hbound.mono (fun t ht => ht.trans (le_abs_self _)))
    have hnorm : lpNorm f q μ ≤ lpNorm (fun t => C * ‖g t‖) q μ := by
      rw [← toReal_eLpNorm hf.aestronglyMeasurable,
        ← toReal_eLpNorm hbudget.aestronglyMeasurable]
      exact ENNReal.toReal_mono hbudget.eLpNorm_ne_top (eLpNorm_mono_ae_real hbound)
    have hscale : lpNorm (fun t => C * ‖g t‖) q μ = C * lpNorm g q μ := by
      change lpNorm (C • fun t => ‖g t‖) q μ = _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hCnonneg,
        lpNorm_norm hgLp.aestronglyMeasurable]
    exact ⟨hmem, hnorm.trans_eq hscale⟩
  · have hCneg : C < 0 := lt_of_not_ge hCnonneg
    have hzeroY (y : Y) : y = 0 := by
      apply norm_eq_zero.1
      apply le_antisymm _ (norm_nonneg y)
      exact (hC y).trans (mul_nonpos_of_nonpos_of_nonneg hCneg.le (norm_nonneg _))
    have hfzero : f = 0 := funext (fun t => hzeroY (f t))
    have hgzero : g =ᵐ[μ] (fun _ => (0 : X)) := by
      filter_upwards [hAE] with t ht
      simpa only [hfzero, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero] using ht.symm
    have hgNorm : lpNorm g q μ = 0 := by
      rw [← toReal_eLpNorm hgLp.aestronglyMeasurable, eLpNorm_congr_ae hgzero]
      change (eLpNorm (0 : α → X) q μ).toReal = 0
      rw [eLpNorm_zero, ENNReal.toReal_zero]
    rw [hfzero]
    exact ⟨MemLp.zero, by rw [lpNorm_zero, hgNorm, mul_zero]⟩

/-- The common null repair and finite simple approximations, including the explicit source errors. -/
private theorem exists_closedSubspace_simple_profiles {α X Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure α) (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (e : Y ≃L[ℝ] S) (g : α → X) (hg : StronglyMeasurable g)
    (hvalues : ∀ᵐ t ∂μ, g t ∈ S) :
    ∃ N : Set α, MeasurableSet N ∧ μ N = 0 ∧
      ∃ f : α → Y, StronglyMeasurable f ∧
        (∀ t ∉ N, (e (f t) : X) = g t) ∧ (∀ t ∈ N, f t = 0) ∧
        ∃ s : ℕ → SimpleFunc α X, ∃ r : ℕ → SimpleFunc α Y,
          (∀ t, Tendsto (fun j => s j t) atTop (𝓝 (e (f t) : X))) ∧
          (∀ j t, ‖s j t-(e (r j t) : X)‖ ≤
            2*Metric.infDist (s j t) (S : Set X)+1/((j : ℝ)+1)) ∧
          (∀ j t, ‖(e (r j t) : X)-(e (f t) : X)‖ ≤
            3*‖s j t-(e (f t) : X)‖+1/((j : ℝ)+1)) ∧
          (∀ j t v, s j t = s j v → r j t = r j v) ∧
          (∀ t, Tendsto (fun j => r j t) atTop (𝓝 (f t))) := by
  exact simple_profiles μ S hS e g hg hvalues

end Wiener.BochnerFoundations
end
