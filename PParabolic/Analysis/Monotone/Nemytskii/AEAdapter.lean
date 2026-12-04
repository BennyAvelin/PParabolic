/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Continuity of Nemytskii maps for almost everywhere strongly measurable source data. -/
module

public import PParabolic.Analysis.Monotone.Nemytskii.Vitali
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Wiener

/-- These private lemmas give `Lᵖ` domination for almost everywhere strongly measurable sequences. The related third-party source is credited to madvorak/nemytskii-lebesgue under Apache-2.0 (`licenses/NemytskiiLebesgue-APACHE-2.0.txt`). -/
private lemma ae_norm_le_add_tsum_dist_of_ae_summable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {g : ℕ → Ω → D} {u : Ω → D}
    (hgu : ∀ᵐ ω : Ω ∂μ, Summable (‖g · ω - u ω‖))
    (n : ℕ) :
    ∀ᵐ ω : Ω ∂μ, ‖g n ω‖ ≤ ‖u ω‖ + ∑' k : ℕ, ‖g k ω - u ω‖ := by
  have ineq : ∀ᵐ ω : Ω ∂μ, ‖g n ω - u ω‖ ≤ ∑' k : ℕ, ‖g k ω - u ω‖ := by
    filter_upwards [hgu] with ω hω using Summable.le_tsum hω n ↓↓(norm_nonneg _)
  filter_upwards [ineq] with ω hω
  simpa using
    le_trans (norm_add_le (u ω) (g n ω - u ω)) <| by
      simpa only [add_le_add_iff_left] using hω

private lemma memLp_norm_add_tsum_dist_of_eastronglyMeas_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {g : ℕ → Ω → D} {u : Ω → D}
    (hg : ∀ n : ℕ, AEStronglyMeasurable (g n) μ)
    (hup : MemLp u p μ)
    (hgp : ∑' n : ℕ, eLpNorm (g n - u) p μ ≠ ⊤) :
    MemLp (fun ω : Ω => ‖u ω‖ + ∑' n : ℕ, ‖g n ω - u ω‖) p μ := by
  have eLpNorm_sum : eLpNorm (fun ω : Ω => ∑' n : ℕ, ‖g n ω - u ω‖) p μ ≤ ∑' n : ℕ, eLpNorm (fun ω : Ω => ‖g n ω - u ω‖) p μ := by
    have eLpNorm_summ :
      ∀ N : ℕ,
        eLpNorm (fun ω : Ω => ∑ n ∈ Finset.range N, ‖g n ω - u ω‖) p μ ≤
        ∑ n ∈ Finset.range N, eLpNorm (fun ω : Ω => ‖g n ω - u ω‖) p μ := by
      intro N
      have eLpNorm_summm :
        ∀ f : ℕ → Ω → ℝ, (∀ n : ℕ, AEStronglyMeasurable (f n) μ) →
          eLpNorm (fun ω : Ω => ∑ n ∈ Finset.range N, f n ω) p μ ≤
          ∑ n ∈ Finset.range N, eLpNorm (f n) p μ := by
        intro f hf
        convert eLpNorm_sum_le _ h1p
        · rw [Finset.sum_apply]
        · infer_instance
        · grind
      exact eLpNorm_summm _ (hg · |>.sub hup.left |>.norm)
    have eLpNorm_suum : Tendsto (fun N : ℕ => eLpNorm (fun ω : Ω => ∑ n ∈ Finset.range N, ‖g n ω - u ω‖) p μ) atTop (𝓝 (eLpNorm (fun ω : Ω => ∑' n : ℕ, ‖g n ω - u ω‖) p μ)) := by
      have eLpNorm_suumm : ∀ᵐ ω : Ω ∂μ, Summable (‖g · ω - u ω‖) := by
        apply_rules [PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas]
        exact (hg · |>.sub hup.aestronglyMeasurable)
      have eLpNorm_suummm : Tendsto (fun N : ℕ => ∫⁻ ω : Ω, ↱(‖∑ n ∈ Finset.range N, ‖g n ω - u ω‖‖ ^ p.toReal) ∂μ) atTop (𝓝 (∫⁻ ω : Ω, ↱(‖∑' n : ℕ, ‖g n ω - u ω‖‖ ^ p.toReal) ∂μ)) := by
        refine' lintegral_tendsto_of_tendsto_of_monotone _ _ _
        · intro n
          have eLpNorm_sum : ∀ n : ℕ, AEMeasurable (fun ω : Ω => ‖g n ω - u ω‖) μ :=
            (hg · |>.sub hup.left |>.norm.aemeasurable)
          apply ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          measurability
        · filter_upwards [eLpNorm_suumm] with ω hω
          refine' fun n : ℕ => fun m : ℕ => fun hnm : n ≤ m => ENNReal.ofReal_le_ofReal _;
          exact Real.rpow_le_rpow (norm_nonneg _) (by
              rw [Real.norm_of_nonneg (Finset.sum_nonneg ↓↓(norm_nonneg _)),
                  Real.norm_of_nonneg (Finset.sum_nonneg ↓↓(norm_nonneg _))]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) ↓↓↓(norm_nonneg _))
            ENNReal.toReal_nonneg
        · filter_upwards [eLpNorm_suumm] with ω hω
          refine' ENNReal.tendsto_ofReal (hω.hasSum.tendsto_sum_nat.norm.rpow tendsto_const_nhds _)
          right
          exact (ENNReal.toReal_pos (PParabolic.Analysis.Internal.ne_zero_of_ge_one h1p) hp)
      convert ENNReal.continuous_rpow_const.continuousAt.tendsto.comp eLpNorm_suummm using 2
      norm_num [eLpNorm]
      any_goals exact p.toReal⁻¹
      · split_ifs <;> simp_all [eLpNorm']
        simp [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, Real.enorm_eq_ofReal_abs]
      · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
        · simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg ↓(norm_nonneg _))]
          congr! 2
          ext ω
          rw [ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg ↓(norm_nonneg _)) ENNReal.toReal_nonneg]
        · exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1p)
        · exact hp
    exact
      le_of_tendsto
        eLpNorm_suum
        (eventually_atTop.← ⟨0, ↓↓(le_trans (by solve_by_elim) (Summable.sum_le_tsum _ ↓↓(by positivity) ENNReal.summable))⟩)
  apply hup.norm.add
  refine' ⟨_, eLpNorm_sum.trans_lt _⟩
  · have ae_summable : ∀ᵐ ω : Ω ∂μ, Summable (‖g · ω - u ω‖) := by
      have := PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas h1p hp (fun n : ℕ => (hg n).sub hup.left) ?_ <;> aesop
    have ae_tendsto : ∀ᵐ ω : Ω ∂μ, Tendsto (∑ i ∈ Finset.range ·, ‖g i ω - u ω‖) atTop (𝓝 (∑' n : ℕ, ‖g n ω - u ω‖)) :=
      ae_summable.mono ↓(·.hasSum.tendsto_sum_nat)
    have aestrongMeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω : Ω => ∑ i ∈ Finset.range n, ‖g i ω - u ω‖) μ := by
      intro n
      have lt_aestrongMeas : ∀ i < n, AEStronglyMeasurable (fun ω : Ω => ‖g i ω - u ω‖) μ :=
        fun i : ℕ => fun hi : i < n => ((hg i).sub hup.left).norm
      induction' n with n ih
      · exact aestronglyMeasurable_const
      · convert
          (ih (fun i : ℕ => fun hi : i < n => lt_aestrongMeas i (Nat.lt_succ_of_lt hi))).add
          (lt_aestrongMeas n n.lt_succ_self)
        simp [Finset.sum_range_succ]
    exact aestronglyMeasurable_of_tendsto_ae _ aestrongMeas ae_tendsto
  · convert lt_top_iff_ne_top.← hgp using 1
    simp [eLpNorm, eLpNorm', hp]

/-- Assuming the stated measurability, continuity, growth, and `Lᵖ` convergence
hypotheses, a Carathéodory superposition preserves convergence in `Lᵖ` to `Lᵠ`. -/
theorem _root_.PParabolic.Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D F : Type*} [NormedAddCommGroup D] [NormedAddCommGroup F]
    {f : Ω → D → F}
    (hf : ∀ x : D, AEStronglyMeasurable (f · x) μ)
    (hc : ∀ᵐ ω : Ω ∂μ, Continuous (f ω))
    {p q : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    (h1q : 1 ≤ q) (hq : q ≠ ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {uₙ : ℕ → Ω → D} (huₙ : ∀ n : ℕ, AEStronglyMeasurable (uₙ n) μ)
    {u : Ω → D} (hup : MemLp u p μ)
    (huuₙ : PParabolic.Analysis.Internal.Function.ConvergesTo uₙ u p μ) :
    (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun n : ℕ => fun ω : Ω => f ω (uₙ n ω)))
      (fun ω : Ω => f ω (u ω)) q μ) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨s', _, hs'⟩ := (PParabolic.Analysis.Internal.Filter.Tendsto.exists_fast_subseq (hf := (huuₙ.comp hs)))
  have tsum_ne_top : ∑' n : ℕ, eLpNorm (uₙ (s (s' n)) - u) p μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs')
    rw [ENNReal.tsum_geometric]
    simp
  have ae_summable : ∀ᵐ ω : Ω ∂μ,
      Summable (fun n : ℕ => ‖uₙ (s (s' n)) ω - u ω‖) :=
    PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas h1p hp
      (fun n : ℕ => (huₙ (s (s' n))).sub hup.1) tsum_ne_top
  have ae_conv_u : ∀ᵐ ω : Ω ∂μ,
      Tendsto (fun k : ℕ => uₙ (s (s' k)) ω) atTop (𝓝 (u ω)) := by
    filter_upwards [ae_summable] with ω hω
    exact tendsto_iff_norm_sub_tendsto_zero.← hω.tendsto_atTop_zero
  have ae_conv_comp : ∀ᵐ ω : Ω ∂μ,
      Tendsto (fun k : ℕ => f ω (uₙ (s (s' k)) ω)) atTop (𝓝 (f ω (u ω))) := by
    filter_upwards [hc, ae_conv_u] with ω hωc hωu
    exact hωc.continuousAt.tendsto.comp hωu
  have huss' : MemLp
      (fun ω : Ω => ‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) p μ :=
    Wiener.memLp_norm_add_tsum_dist_of_eastronglyMeas_of_memLp h1p hp
      (fun n : ℕ => huₙ (s (s' n))) hup tsum_ne_top
  have ae_bound_u : ∀ k : ℕ, ∀ᵐ ω : Ω ∂μ,
      ‖uₙ (s (s' k)) ω‖ ≤ ‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖ :=
    fun k => Wiener.ae_norm_le_add_tsum_dist_of_ae_summable ae_summable k
  have ae_bound_comp : ∀ k : ℕ, ∀ᵐ ω : Ω ∂μ,
      ‖f ω (uₙ (s (s' k)) ω)‖ ≤
        |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal := by
    intro k
    filter_upwards [hfaCpq, ae_bound_u k] with ω hgrowth hu_bound
    calc
      ‖f ω (uₙ (s (s' k)) ω)‖ ≤ |a ω| + C * ‖uₙ (s (s' k)) ω‖ ^ (p / q).toReal :=
        hgrowth _
      _ ≤ |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal := by
        gcongr
  have hfu : AEStronglyMeasurable (fun ω : Ω => f ω (u ω)) μ :=
    PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas hf hc hup.1
  have hfuq : MemLp (fun ω : Ω => f ω (u ω)) q μ :=
    PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
      (zero_lt_one.trans_le h1p) hp h1q hq haq hC hfaCpq hup hfu
  have ae_memLp_comp : MemLp
      (fun ω : Ω => (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal) q μ := by
    convert huss'.norm_rpow_div (p / q) using 1
    · ext ω
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))]
    · rw [ENNReal.div_div_cancel] <;> aesop
  have dom_memLp : MemLp
      (fun ω : Ω => |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal) q μ :=
    MemLp.add haq.abs (ae_memLp_comp.const_mul C)
  have comp_meas : ∀ k : ℕ,
      AEStronglyMeasurable (fun ω : Ω => f ω (uₙ (s (s' k)) ω)) μ := by
    intro k
    exact PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas
      hf hc (huₙ (s (s' k)))
  exact ⟨s', PParabolic.Analysis.Internal.convergesTo_of_tendsTo_of_growth_of_aestronglyMeas
    h1q hq comp_meas hfuq dom_memLp ae_bound_comp ae_conv_comp⟩

end Wiener
