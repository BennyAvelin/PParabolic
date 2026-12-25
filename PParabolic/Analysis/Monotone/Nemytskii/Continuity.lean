/- Copyright (c) madvorak. Licensed under the Apache License, Version 2.0. -/
-- Adapted from madvorak/nemytskii-lebesgue @6687de3845e3111c6ed14c2ce0b001afb9eb0a7f NemytskiiLebesgue/Continuity.lean (Apache-2.0)
module

public import PParabolic.Analysis.Monotone.Nemytskii.Caratheodory
public import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Cases
namespace Filter
end Filter
namespace Filter.Tendsto
end Filter.Tendsto
namespace Function
end Function
namespace Function.IsCaratheodory
end Function.IsCaratheodory


@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- A sequence of functions `f` converges to a function `g` in the L`p` norm with respect to a measure `μ`. -/
def _root_.PParabolic.Analysis.Internal.Function.ConvergesTo
    {Ω : Type*} [MeasurableSpace Ω]
    {D : Type*} [NormedAddCommGroup D]
    (f : ℕ → Ω → D) (g : Ω → D) (p : ℝ≥0∞) (μ : Measure Ω) :
    Prop :=
  Tendsto (fun n : ℕ => eLpNorm (f n - g) p μ) atTop (𝓝 0)

lemma _root_.PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {F : Type*} [NormedAddCommGroup F]
    {f : Ω → D → F}
    {p : ℝ≥0∞} (h0p : 0 < p) (hp : p ≠ ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q ≠ ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {u : Ω → D} (hup : MemLp u p μ)
    (hfu : AEStronglyMeasurable (fun ω : Ω => f ω (u ω)) μ) :
    MemLp (fun ω : Ω => f ω (u ω)) q μ := by
  have hfuaCpq : ∀ᵐ ω : Ω ∂μ, ‖f ω (u ω)‖ ≤ |a ω| + C * ‖u ω‖ ^ (p / q).toReal := by
    filter_upwards [hfaCpq] with ω hω using hω (u ω)
  have integrabl : Integrable (fun ω : Ω => (|a ω| + C * ‖u ω‖ ^ (p / q).toReal) ^ q.toReal) μ := by
    have integrab :
        Integrable (fun ω : Ω => |a ω| ^ q.toReal) μ ∧
        Integrable (fun ω : Ω => (C * ‖u ω‖ ^ (p / q).toReal) ^ q.toReal) μ := by
      constructor
      · have := haq.integrable_norm_rpow
        aesop
      · have integra : Integrable (‖u ·‖ ^ p.toReal) μ := by
          convert hup.integrable_norm_rpow _ using 1 <;> aesop
        convert integra.const_mul (C ^ q.toReal) using 2
        rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg (u _)) (p / q).toReal),
            ←Real.rpow_mul (norm_nonneg _),
            ENNReal.toReal_div,
            div_mul_cancel₀ _ (ne_of_gt (ENNReal.toReal_pos (PParabolic.Analysis.Internal.ne_zero_of_ge_one h1q) hq))]
    apply ((integrab.left.add integrab.right).const_mul (2 ^ q.toReal)).mono'
    · exact ((haq.aestronglyMeasurable.norm.add ((hup.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable.const_mul C)).aemeasurable.pow_const _).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (by positivity)]
      have ineq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ q.toReal ≤ 2 ^ q.toReal * (x ^ q.toReal + y ^ q.toReal) := by
        intro x y hx hy
        have ineq : (x + y) ^ q.toReal ≤ (2 * max x y) ^ q.toReal :=
          Real.rpow_le_rpow (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) ENNReal.toReal_nonneg
        rw [Real.mul_rpow zero_le_two (le_sup_of_le_right hy)] at ineq
        apply ineq.trans
        apply mul_le_mul_of_nonneg_left
        · rw [max_def_lt]
          split_ifs <;> linarith [Real.rpow_nonneg hx q.toReal, Real.rpow_nonneg hy q.toReal]
        · positivity
      exact ineq |a ω| _ (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
  have integrble : Integrable (fun ω : Ω => ‖f ω (u ω)‖ ^ q.toReal) μ := by
    refine' integrabl.mono' _ _
    · exact (hfu.norm.aemeasurable.pow_const q.toReal).aestronglyMeasurable
    · filter_upwards [hfuaCpq] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (f ω (u ω))) q.toReal)]
      exact Real.rpow_le_rpow (norm_nonneg (f ω (u ω))) hω ENNReal.toReal_nonneg
  exact (integrable_norm_rpow_iff hfu (zero_lt_one.trans_le h1q).ne' hq).1 integrble

theorem _root_.PParabolic.Analysis.Internal.Function.IsCaratheodory.memLp_nemytskii_of_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {F : Type*} [NormedAddCommGroup F]
    {f : Ω → D → F} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q ≠ ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {u : Ω → D} (hup : MemLp u p μ) :
    MemLp (fun ω : Ω => f ω (u ω)) q μ := by
  apply PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable (zero_lt_one.trans_le h1p) hp h1q hq haq hC hfaCpq hup
  exact hf.aestronglyMeas_nemytskii_of_aestronglyMeas hup.aestronglyMeasurable

private theorem Function.IsCaratheodory.memLp_nemytskii_of_growth_real
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {m k : ℕ}
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p < ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q < ⊤)
    {f : Ω → ℝ^m → ℝ^k} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : ℝ^m, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {u : Ω → ℝ^m} (hup : MemLp u p μ) :
    MemLp (fun ω : Ω => f ω (u ω)) q μ :=
  hf.memLp_nemytskii_of_growth h1p hp.ne_top h1q hq.ne_top haq hC hfaCpq hup

theorem _root_.PParabolic.Analysis.Internal.Function.IsCaratheodory.memLp_nemytskii_of_growth_of_holderConjugate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {f : Ω → D → D} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {a : Ω → ℝ} (haq : MemLp a ↱q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q))
    {u : Ω → D} (hup : MemLp u ↱p μ) :
    MemLp (fun ω : Ω => f ω (u ω)) ↱q μ := by
  have hp : 1 ≤ p := by
    rw [Real.holderConjugate_iff] at hpq
    exact hpq.left.le
  have hq : 1 ≤ q := by
    rw [Real.holderConjugate_comm, Real.holderConjugate_iff] at hpq
    exact hpq.left.le
  exact
    hf.memLp_nemytskii_of_growth
      (by rwa [ENNReal.one_le_ofReal]) ENNReal.ofReal_ne_top
      (by rwa [ENNReal.one_le_ofReal]) ENNReal.ofReal_ne_top
      haq hC (PParabolic.Analysis.Internal.ofReal_div_ofReal_toReal (zero_le_one.trans hp) (zero_le_one.trans hq) ▸ hfaCpq)
      hup

lemma _root_.PParabolic.Analysis.Internal.convergesTo_of_tendsTo_of_growth_of_aestronglyMeas
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {f : ℕ → Ω → F} (f_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ)
    {g : Ω → F} (hgp : MemLp g p μ)
    {l : Ω → ℝ} (hlp : MemLp l p μ)
    (hfl : ∀ n : ℕ, ∀ᵐ ω : Ω ∂μ, ‖f n ω‖ ≤ l ω)
    (hfg : ∀ᵐ ω : Ω ∂μ, Tendsto (fun n : ℕ => f n ω) atTop (𝓝 (g ω))) :
    (PParabolic.Analysis.Internal.Function.ConvergesTo (f := f) g p μ) := by
  apply tendsto_Lp_of_tendsto_ae h1p hp f_meas hgp _ _ hfg
  · have hl := unifIntegrable_const (ι := ℕ) h1p hp hlp
    apply unifIntegrable_iff'.2
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := unifIntegrable_iff'.1 hl ε hε
    refine ⟨δ, hδ, fun n s hs hμs => le_trans ?_ (hsmall n s hs hμs)⟩
    exact eLpNorm_mono_ae (f_meas n).restrict
      (ae_restrict_of_ae ((hfl n).mono fun _ hx => hx.trans (le_abs_self _)))
  · intro ε hε
    obtain ⟨s, hs, hfinite, hsmall⟩ := hlp.exists_eLpNorm_indicator_compl_lt hp hε.ne'
    refine ⟨s, hfinite.ne, fun n => le_trans ?_ hsmall.le⟩
    apply eLpNorm_mono_ae ((f_meas n).indicator hs.compl)
    filter_upwards [hfl n] with x hx
    by_cases hxs : x ∈ s <;> simp [hxs]
    exact hx.trans (le_abs_self _)

lemma _root_.PParabolic.Analysis.Internal.Filter.Tendsto.exists_fast_subseq
    {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n : ℕ, f (s n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ≤ (1 / 2) ^ k :=
    fun k : ℕ => by simpa using hf.eventually (ge_mem_nhds <| ENNReal.pow_pos (by norm_num) _)
  choose N hN using hN
  exact ⟨fun n : ℕ => n.recOn (N 0) fun k : ℕ => fun m : ℕ => (N (k + 1)) ⊔ (m + 1),
    strictMono_nat_of_lt_succ (by simp),
    (hN _ _ <| ·.recOn (by norm_num) (by simp))⟩

lemma _root_.PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {g : ℕ → Ω → D} (hg : ∀ n : ℕ, AEStronglyMeasurable (g n) μ) (hgp : ∑' n : ℕ, eLpNorm (g n) p μ ≠ ⊤) :
    ∀ᵐ ω : Ω ∂μ, Summable (‖g · ω‖) := by
  exact MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top h1p hgp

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
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1p).ne'
  letI : Fact (1 ≤ p) := ⟨h1p⟩
  let d (n : ℕ) : Ω → ℝ := fun x => ‖g n x - u x‖
  have hdNorm (n : ℕ) : eLpNorm (d n) p μ = eLpNorm (g n - u) p μ :=
    eLpNorm_norm _ ((hg n).sub hup.aestronglyMeasurable)
  have hdMem (n : ℕ) : MemLp (d n) p μ := by
    refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 ?_
    rw [hdNorm]
    exact (ENNReal.le_tsum (f := fun n => eLpNorm (g n - u) p μ) n).trans_lt hgp.lt_top
  let v (n : ℕ) : Lp ℝ p μ := (hdMem n).toLp (d n)
  have hvNorm (n : ℕ) : ‖v n‖ₑ = eLpNorm (g n - u) p μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hdMem n).coeFn_toLp, hdNorm]
  have hvSum : ∑' n, ‖v n‖ₑ ≠ ∞ := by simpa only [hvNorm] using hgp
  have hvs : ∀ᵐ x ∂μ, ∀ n, (v n : Ω → ℝ) x = d n x :=
    ae_all_iff.2 fun n => (hdMem n).coeFn_toLp
  apply hup.norm.add
  apply (Lp.memLp (∑' n, v n)).ae_eq
  filter_upwards [Lp.coeFn_tsum hvSum, hvs] with x hx hxe
  exact hx.trans (tsum_congr hxe)

theorem _root_.PParabolic.Analysis.Internal.Function.IsCaratheodory.nemytskii_seqContinuous_of_aestronglyMeas_of_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {F : Type*} [NormedAddCommGroup F]
    {f : Ω → D → F} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q ≠ ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {uₙ : ℕ → Ω → D} (huₙ : ∀ n : ℕ, AEStronglyMeasurable (uₙ n) μ)
    {u : Ω → D} (hup : MemLp u p μ)
    (huuₙ : (PParabolic.Analysis.Internal.Function.ConvergesTo (f := uₙ) u p μ)) :
    (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun n : ℕ => fun ω : Ω => f ω (uₙ n ω))) (fun ω : Ω => f ω (u ω)) q μ) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨s', _, hs'⟩ := (PParabolic.Analysis.Internal.Filter.Tendsto.exists_fast_subseq (hf := (huuₙ.comp hs)))
  have tsum_ne_top : ∑' n : ℕ, eLpNorm (uₙ (s (s' n)) - u) p μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs')
    rw [ENNReal.tsum_geometric]
    simp
  have ae_summable : ∀ᵐ ω : Ω ∂μ, Summable (fun n : ℕ => ‖uₙ (s (s' n)) ω - u ω‖) :=
    PParabolic.Analysis.Internal.ae_summable_norm_of_tsum_eLpNorm_ne_top_of_aestronglyMeas h1p hp
      (fun n : ℕ => (huₙ (s (s' n))).sub hup.aestronglyMeasurable) tsum_ne_top
  have ae_conv_u : ∀ᵐ ω : Ω ∂μ, Tendsto (fun k : ℕ => uₙ (s (s' k)) ω) atTop (𝓝 (u ω)) := by
    filter_upwards [ae_summable] with ω hω using tendsto_iff_norm_sub_tendsto_zero.← hω.tendsto_atTop_zero
  have ae_conv_comp : ∀ᵐ ω : Ω ∂μ,
      Tendsto (fun k : ℕ => f ω ((uₙ (s (s' k))) ω)) atTop (𝓝 (f ω (u ω))) := by
    filter_upwards [hf.ae_continuous, ae_conv_u] with ω ω_cont ω_conv
    exact ω_cont.continuousAt.tendsto.comp ω_conv
  have huss' : MemLp (fun ω : Ω => ‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) p μ :=
    memLp_norm_add_tsum_dist_of_eastronglyMeas_of_memLp h1p hp (fun n : ℕ => huₙ (s (s' n))) hup tsum_ne_top
  have ae_bound_u : ∀ k : ℕ, ∀ᵐ ω : Ω ∂μ,
      ‖uₙ (s (s' k)) ω‖ ≤ ‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖ :=
    ae_norm_le_add_tsum_dist_of_ae_summable ae_summable
  have ae_bound_comp : ∀ k : ℕ, ∀ᵐ ω : Ω ∂μ,
      ‖f ω (uₙ (s (s' k)) ω)‖ ≤ |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal := by
    intro k
    filter_upwards [hfaCpq, ae_bound_u k] with ω ω_bound _
    calc ‖f ω ((uₙ (s (s' k))) ω)‖ = ‖f ω (uₙ (s (s' k)) ω)‖ := rfl
      _ ≤ |a ω| + C * ‖uₙ (s (s' k)) ω‖ ^ (p / q).toReal := ω_bound _
      _ ≤ |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal := by gcongr
  have dom_memLp : MemLp (fun ω : Ω => |a ω| + C * (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal) q μ :=
    have ae_memLp_comp : MemLp (fun ω : Ω => (‖u ω‖ + ∑' n : ℕ, ‖uₙ (s (s' n)) ω - u ω‖) ^ (p / q).toReal) q μ := by
      have hp0 := (zero_lt_one.trans_le h1p).ne'
      have hq0 := (zero_lt_one.trans_le h1q).ne'
      convert huss'.norm_rpow_div (q := p / q) (Or.inl hp0) (ENNReal.div_ne_top hp hq0) using 1
      · ext x
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (tsum_nonneg ↓(norm_nonneg _)))]
      · exact (ENNReal.div_div_cancel hp0 hp).symm
    MemLp.add haq.abs (ae_memLp_comp.const_mul C)
  have hfuq : MemLp (fun ω : Ω => f ω (u ω)) q μ :=
    PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable (zero_lt_one.trans_le h1p) hp h1q hq haq hC hfaCpq hup
      (hf.aestronglyMeas_nemytskii_of_aestronglyMeas hup.aestronglyMeasurable)
  have comp_meas : ∀ k : ℕ, AEStronglyMeasurable (fun ω : Ω => f ω (uₙ (s (s' k)) ω)) μ := by
    intro k
    obtain ⟨vₙ, hvₙ⟩ :
      ∃ vₙ : ℕ → Ω → D,
        (∀ n : ℕ, StronglyMeasurable (vₙ n)) ∧ (∀ᵐ ω : Ω ∂μ, Tendsto (vₙ · ω) atTop (𝓝 (uₙ (s (s' k)) ω))) := by
      obtain ⟨vₙ, hvₙ⟩ := huₙ (s (s' k))
      use ↓vₙ, ↓hvₙ.left
      filter_upwards [hvₙ.right] with ω hω
      simp [hω]
    have hfvₙ : ∀ n : ℕ, AEStronglyMeasurable (fun ω : Ω => f ω (vₙ n ω)) μ := by
      intro n
      have aesm : ∀ x : D, AEStronglyMeasurable (f · x) μ :=
        (hf.isStronglyMeasurable ·|>.aestronglyMeasurable)
      obtain ⟨s, hs⟩ := hvₙ.left n
      have sfaesm : ∀ s : SimpleFunc Ω D, AEStronglyMeasurable (fun ω : Ω => f ω (s ω)) μ := by
        intro s
        induction' s using SimpleFunc.induction with x s hs s₁ s₂ hss hs₁ hs₂
        · convert AEStronglyMeasurable.add ((aesm 0).indicator hs.compl) ((aesm x).indicator hs) using 1
          ext ω
          by_cases hω : ω ∈ s <;> simp [hω]
        · show AEStronglyMeasurable (fun ω : Ω => f ω (s₁ ω + s₂ ω)) μ
          have hfss : ∀ ω : Ω, f ω (s₁ ω + s₂ ω) = f ω (s₁ ω) + f ω (s₂ ω) - f ω 0 := by
            intro ω
            by_cases hωs₁ : s₁ ω = 0 <;> by_cases hωs₂ : s₂ ω = 0 <;> simp_all [Function.support]
            exfalso
            exact hss.le_bot ⟨hωs₁, hωs₂⟩
          convert (hs₁.add hs₂).sub (aesm 0)
          simp [hfss]
      apply aestronglyMeasurable_of_tendsto_ae atTop (sfaesm <| s ·)
      filter_upwards [hf.ae_continuous] with ω hω
      exact hω.continuousAt.tendsto.comp (hs ω)
    apply aestronglyMeasurable_of_tendsto_ae atTop hfvₙ
    filter_upwards [hf.ae_continuous, hvₙ.right] with ω hω₁ hω₂ using hω₁.continuousAt.tendsto.comp hω₂
  exact ⟨s', PParabolic.Analysis.Internal.convergesTo_of_tendsTo_of_growth_of_aestronglyMeas h1q hq comp_meas hfuq dom_memLp ae_bound_comp ae_conv_comp⟩

private theorem Function.IsCaratheodory.nemytskii_seqContinuous_of_memLp_of_growth_real
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {m k : ℕ}
    {f : Ω → ℝ^m → ℝ^k} (hf : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := f) μ))
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p < ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q < ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : ℝ^m, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {uₙ : ℕ → Ω → ℝ^m} (huₙ : ∀ n : ℕ, MemLp (uₙ n) p μ)
    {u : Ω → ℝ^m} (hup : MemLp u p μ)
    (huuₙ : (PParabolic.Analysis.Internal.Function.ConvergesTo (f := uₙ) u p μ)) :
    (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun n : ℕ => fun ω : Ω => f ω (uₙ n ω))) (fun ω : Ω => f ω (u ω)) q μ) :=
  hf.nemytskii_seqContinuous_of_aestronglyMeas_of_growth h1p hp.ne_top h1q hq.ne_top haq hC hfaCpq (huₙ ·|>.aestronglyMeasurable) hup huuₙ
