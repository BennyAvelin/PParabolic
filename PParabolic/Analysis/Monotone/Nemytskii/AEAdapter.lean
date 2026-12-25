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
  let partialSum (N : ℕ) (ω : Ω) : ℝ := ∑ n ∈ Finset.range N, ‖g n ω - u ω‖
  let total (ω : Ω) : ℝ := ∑' n : ℕ, ‖g n ω - u ω‖
  have hpartial (N : ℕ) : AEStronglyMeasurable (partialSum N) μ := by
    induction N with
    | zero => simpa [partialSum] using (aestronglyMeasurable_const (b := (0 : ℝ)) (μ := μ))
    | succ N ih =>
      convert ih.add (((hg N).sub hup.aestronglyMeasurable).norm) using 1
      funext ω
      simp only [partialSum, Finset.sum_range_succ, Pi.add_apply, Pi.sub_apply]
  have hsum : ∀ᵐ ω ∂μ, Summable (fun n => ‖g n ω - u ω‖) :=
    PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas
      h1p hp (fun n => (hg n).sub hup.aestronglyMeasurable) hgp
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => partialSum n ω) atTop (𝓝 (total ω)) :=
    hsum.mono fun _ h => h.hasSum.tendsto_sum_nat
  have hm := aestronglyMeasurable_of_tendsto_ae atTop hpartial ht
  have hbound (N : ℕ) : eLpNorm (partialSum N) p μ ≤ ∑' n, eLpNorm (g n - u) p μ := by
    have heq : partialSum N = ∑ n ∈ Finset.range N, (fun ω => ‖g n ω - u ω‖) := by
      funext ω
      rw [Finset.sum_apply]
    rw [heq]
    apply (eLpNorm_sum_le h1p).trans
    calc
      _ = ∑ n ∈ Finset.range N, eLpNorm (g n - u) p μ := by
        apply Finset.sum_congr rfl
        intro n _
        exact eLpNorm_norm (g n - u) ((hg n).sub hup.aestronglyMeasurable)
      _ ≤ ∑' n, eLpNorm (g n - u) p μ :=
        ENNReal.sum_le_tsum _
  have hnorm := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hpartial hm ht
  exact hup.norm.add ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le h1p)).2
    (hnorm.trans_lt hgp.lt_top))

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
      (fun n : ℕ => (huₙ (s (s' n))).sub hup.aestronglyMeasurable) tsum_ne_top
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
    PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas hf hc hup.aestronglyMeasurable
  have hfuq : MemLp (fun ω : Ω => f ω (u ω)) q μ :=
    PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
      (zero_lt_one.trans_le h1p) hp h1q hq haq hC hfaCpq hup hfu
  have ae_memLp_comp : MemLp
      (fun ω : Ω => (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal) q μ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1p).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le h1q).ne'
    have hdiv : p / q ≠ ∞ := ENNReal.div_ne_top hp hq0
    convert huss'.norm_rpow_div (q := p / q) (Or.inl hp0) hdiv using 1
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
