/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Analysis.LpSections
public import PParabolic.Analysis.MovingTimeAverages
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Exact equal-exponent product/Bochner norm identification on arbitrary
sigma-finite spatial measure; all integrals follow from actual membership. -/
theorem _root_.PParabolic.Comparison.Internal.norm_toLp_sections {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) [SigmaFinite μ]
    (p : PParabolic.Exponent) {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) :
    ‖hf.toLp f‖ = ‖hF.toLp F‖ := by
  have hn (v : Lp E p.q μ) : ‖v‖^p.val = ∫ x, ‖v x‖^p.val ∂μ :=
    PParabolic.Analysis.Internal.lp_norm_rpow_integral p v
  have hfint : Integrable (fun y => ‖f y‖^p.val) (μ.prod volume) := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpq := PParabolic.Analysis.Internal.lp_norm_rpow_integral p (hf.toLp f)
  have hFt := PParabolic.Analysis.Internal.lp_norm_rpow_integral p (hF.toLp F)
  have hprod : ‖hf.toLp f‖^p.val = ∫ t, ∫ x, ‖f (x,t)‖^p.val ∂μ := by
    rw [hpq]
    calc
      _ = ∫ y, ‖f y‖^p.val ∂μ.prod volume :=
        integral_congr_ae (hf.coeFn_toLp.fun_comp fun a => ‖a‖^p.val)
      _ = _ := integral_prod_symm _ hfint
  have htime : ‖hF.toLp F‖^p.val = ∫ t, ∫ x, ‖f (x,t)‖^p.val ∂μ := by
    rw [hFt]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp,hs] with t ht hst
    rw [ht,hn]
    exact integral_congr_ae (hst.fun_comp fun a => ‖a‖^p.val)
  exact Real.rpow_left_injOn p.pos.ne' (norm_nonneg _) (norm_nonneg _) (hprod.trans htime.symm)

/-- Strong genuine Bochner averaging gives the actual raw product Lp limit.
Raw average membership is a calculus input, constructed from source data by consumers. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_raw_average_of_sections {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) {l : Filter ι}
    {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t))
    {s : ι → ℝ} (hpos : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0))
    (havs : ∀ i, MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2)
      p.q (μ.prod volume)) :
    Tendsto (fun i => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)
      p.q (μ.prod volume)) l (𝓝 0) := by
  have havF (i : ι) := PParabolic.Analysis.Internal.memLp_movingTimeAverage p hF (hpos i)
  have hn (i : ι) :
      ‖((havs i).sub hf).toLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)‖ =
      ‖((havF i).sub hF).toLp (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t-F t)‖ := by
    apply PParabolic.Comparison.Internal.norm_toLp_sections μ p
    filter_upwards [hs] with t ht
    exact (Lp.coeFn_sub _ _).trans ((PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p hf hF hs (s i) t).sub ht)
  have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hF hpos hst
  apply (ENNReal.tendsto_toReal_zero_iff (fun i => ((havs i).sub hf).eLpNorm_ne_top)).mp
  have hr := (ENNReal.tendsto_toReal_zero_iff (fun i => ((havF i).sub hF).eLpNorm_ne_top)).mpr ht
  have hne (i : ι) :
      (eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y) p.q (μ.prod volume)).toReal =
      (eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t-F t) p.q volume).toReal := by
    simpa only [Lp.norm_toLp] using hn i
  exact hr.congr' (Eventually.of_forall fun i => (hne i).symm)
end Wiener
