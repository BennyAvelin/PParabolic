/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Comparison.DifferenceEnergy.PowerIntegrability
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- The Hilbert L2 norm identity for an actual raw representative. -/
theorem _root_.PParabolic.Comparison.Internal.norm_sq_toLp_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Genuine equal-exponent L2 sections have exactly the product L2 norm. -/
private theorem norm_toLp_two_sections {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {f : α × ℝ → ℝ}
    {F : ℝ → Lp ℝ 2 μ} (hf : MemLp f 2 (μ.prod volume)) (hF : MemLp F 2 volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → ℝ) =ᵐ[μ] fun x => f (x,t)) :
    ‖hf.toLp f‖ = ‖hF.toLp F‖ := by
  have hsq : ‖hf.toLp f‖^2 = ‖hF.toLp F‖^2 := by
    rw [PParabolic.Comparison.Internal.norm_sq_toLp_two _ hf,PParabolic.Comparison.Internal.norm_sq_toLp_two _ hF,integral_prod_symm _ hf.norm.integrable_sq]
    apply integral_congr_ae
    filter_upwards [hs] with t ht
    have hn := PParabolic.Comparison.Internal.norm_sq_toLp_two μ (Lp.memLp (F t))
    simp only [Lp.toLp_coeFn] at hn
    rw [hn]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  nlinarith [norm_nonneg (hf.toLp f),norm_nonneg (hF.toLp F)]

/-- The moving-average section theorem with its exponent index explicit. -/
private theorem moving_average_sections_index {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q = p.q) {f : α × ℝ → ℝ} {F : ℝ → Lp ℝ q μ}
    (hf : MemLp f q (μ.prod volume)) (hF : MemLp F q volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → ℝ) =ᵐ[μ] fun x => f (x,t)) (h t : ℝ) :
    ((PParabolic.Analysis.Internal.movingTimeAverage h F t : Lp ℝ q μ) : α → ℝ) =ᵐ[μ]
      fun x => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t := by
  subst q
  exact PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p hf hF hs h t

/-- Strong Bochner Steklov convergence is genuine raw product L2 convergence,
with the actual averaged spatial representative. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_raw_average_L2_of_sections {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {l : Filter ι} {f : α × ℝ → ℝ}
    {F : ℝ → Lp ℝ 2 μ} (hf : MemLp f 2 (μ.prod volume)) (hF : MemLp F 2 volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → ℝ) =ᵐ[μ] fun x => f (x,t))
    {s : ι → ℝ} (hpos : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)
      2 (μ.prod volume)) l (𝓝 0) := by
  let p : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hp : p.q = 2 := by norm_num [p,PParabolic.Exponent.q]
  have hf' : MemLp f p.q (μ.prod volume) := by rw [hp];exact hf
  have hF' : MemLp F p.q volume := by rw [hp];exact hF
  have hsec (i : ι) (t : ℝ) :
      ((PParabolic.Analysis.Internal.movingTimeAverage (s i) F t : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
        fun x => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (x,r)) t := by
    exact Wiener.moving_average_sections_index μ p 2 hp.symm hf hF hs (s i) t
  have hav (i : ι) : MemLp (PParabolic.Analysis.Internal.movingTimeAverage (s i) F) 2 volume := by
    have hh := PParabolic.Analysis.Internal.memLp_movingTimeAverage p hF' (hpos i)
    rw [hp] at hh
    exact hh
  have hnorm (i : ι) :
      ‖((PParabolic.Comparison.Internal.memLp_two_raw_average μ hf (hpos i)).sub hf).toLp
        (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)‖ =
      ‖((hav i).sub hF).toLp (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t-F t)‖ := by
    apply Wiener.norm_toLp_two_sections μ
    filter_upwards [hs] with t ht
    exact (Lp.coeFn_sub _ _).trans ((hsec i t).sub ht)
  have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hF' hpos hst
  rw [hp] at ht
  apply (ENNReal.tendsto_toReal_zero_iff (fun i =>
    ((PParabolic.Comparison.Internal.memLp_two_raw_average μ hf (hpos i)).sub hf).eLpNorm_ne_top)).mp
  have hr := (ENNReal.tendsto_toReal_zero_iff (fun i => ((hav i).sub hF).eLpNorm_ne_top)).mpr ht
  have hn (i : ι) :
      (eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y) 2 (μ.prod volume)).toReal =
      (eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t-F t) 2 volume).toReal := by
    simpa only [Lp.norm_toLp] using hnorm i
  exact hr.congr' (Eventually.of_forall fun i => (hn i).symm)
end Wiener
