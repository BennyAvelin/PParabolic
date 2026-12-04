/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothPoincare
public import PParabolic.FunctionSpaces.Sobolev.Periodic.SimultaneousDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem valueL2_norm_sq_integral {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (v : ValueL2 n ℓ) :
    (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) = ‖v‖ ^ (2 : ℕ) := by
  have hnorm : ‖v‖ = (∫ z, ‖v z‖ ^ (2 : ℝ) ∂torusVolume n ℓ) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      (Lp.memLp v)]
    rw [ENNReal.toReal_ofReal]
    · norm_num
    · have hI : 0 ≤ ∫ z, ‖v z‖ ^ (2 : ℝ) ∂torusVolume n ℓ :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
      exact Real.rpow_nonneg hI _
  have hnorm' : ‖v‖ =
      (∫ z, |v z| ^ (2 : ℝ) ∂torusVolume n ℓ) ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_eq_abs] using hnorm
  have hint : (∫ z, |v z| ^ (2 : ℝ) ∂torusVolume n ℓ) =
      ∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards with z
    simpa using (Real.rpow_natCast (|v z|) 2)
  rw [hint] at hnorm'
  have hI : 0 ≤ ∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
  have hsqrt : Real.sqrt (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) = ‖v‖ := by
    have hs := hnorm'.symm
    rw [← Real.sqrt_eq_rpow] at hs
    exact hs
  calc
    (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) =
        Real.sqrt (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) ^ 2 := by
          symm
          exact Real.sq_sqrt hI
    _ = ‖v‖ ^ 2 := by rw [hsqrt]

private theorem torusMean_congr_ae {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f g : FlatTorus n ℓ → ℝ}
    (hfg : f =ᵐ[torusVolume n ℓ] g) : torusMean ℓ f = torusMean ℓ g := by
  simp only [torusMean]
  rw [integral_congr_ae hfg]

private theorem torusMean_value2_sub {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (a b : Graph n ℓ p) :
    torusMean ℓ (value2 (a - b) : FlatTorus n ℓ → ℝ) =
      torusMean ℓ (value2 a : FlatTorus n ℓ → ℝ) -
        torusMean ℓ (value2 b : FlatTorus n ℓ → ℝ) := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := hμ
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hIntA : Integrable (value2 a : FlatTorus n ℓ → ℝ) μ :=
    (Lp.memLp (value2 a)).integrable (by norm_num)
  have hIntB : Integrable (value2 b : FlatTorus n ℓ → ℝ) μ :=
    (Lp.memLp (value2 b)).integrable (by norm_num)
  have hSub : (value2 (a - b) : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (fun z => value2 a z - value2 b z) := by
    rw [show value2 (a - b) = value2 a - value2 b from rfl]
    convert Lp.coeFn_sub (value2 a) (value2 b) using 1 <;> ext z <;> rfl
  simp only [torusMean]
  rw [integral_congr_ae hSub, integral_sub hIntA hIntB]
  ring

theorem graph_mean_bound {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) :
    |torusMean ℓ (value2 u : FlatTorus n ℓ → ℝ)| ≤
      (ℓ ^ n) ^ (-(1 / 2 : ℝ)) * ‖value2 u‖ := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let m : ℝ := ℓ ^ n
  let f : FlatTorus n ℓ → ℝ := value2 u
  have hℓ : 0 < ℓ := Fact.out
  have hm : 0 < m := by dsimp [m]; exact pow_pos hℓ n
  have hμfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := hμfinite
  have hmass : μ.real Set.univ = m := by
    dsimp [μ, m, Measure.real]
    rw [torusVolume_univ, ENNReal.toReal_ofReal (by positivity : 0 ≤ ℓ ^ n)]
  have hf : MemLp f (ENNReal.ofReal 2) μ := by
    simpa [f, μ] using (Lp.memLp (value2 u))
  have hone : MemLp (fun _ : FlatTorus n ℓ => (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    memLp_const 1
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hone
  have hholder' :
      (∫ z, |f z| ∂μ) ≤
        (∫ z, |f z| ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) := by
    have hconst : (∫ z, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) = m := by
      simp [hmass]
    have h := hholder
    simpa [Real.norm_eq_abs, hconst, hmass] using h
  have hnormInt : (∫ z, |f z| ^ (2 : ℕ) ∂μ) = ‖value2 u‖ ^ (2 : ℕ) := by
    simpa [f, μ] using valueL2_norm_sq_integral (value2 u)
  have hmeanInt :
      |torusMean ℓ f| = |(∫ z, f z ∂μ) / m| := by
    simp [torusMean, f, μ, m]
  rw [hmeanInt]
  have habs : |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
  have hbound : |∫ z, f z ∂μ| ≤ ‖value2 u‖ * m ^ (1 / 2 : ℝ) := by
    calc
      |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := habs
      _ ≤ (∫ z, |f z| ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) := hholder'
      _ = _ := by
        rw [hnormInt, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (norm_nonneg (value2 u))]
  have hdiv : |(∫ z, f z ∂μ) / m| ≤ ‖value2 u‖ * m ^ (-(1 / 2 : ℝ)) := by
    rw [abs_div, abs_of_pos hm]
    calc
      |∫ z, f z ∂μ| / m ≤ (‖value2 u‖ * m ^ (1 / 2 : ℝ)) / m :=
        div_le_div_of_nonneg_right hbound hm.le
      _ = ‖value2 u‖ * m ^ (-(1 / 2 : ℝ)) := by
        have hpow : m ^ (1 / 2 : ℝ) / m = m ^ (-(1 / 2 : ℝ)) := by
          calc
            m ^ (1 / 2 : ℝ) / m = m ^ (1 / 2 : ℝ) / m ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = m ^ (1 / 2 - 1 : ℝ) := by rw [← Real.rpow_sub hm]
            _ = m ^ (-(1 / 2 : ℝ)) := by congr 1 <;> ring
        rw [mul_div_assoc, hpow]
  simpa [m, mul_comm] using hdiv

theorem graph_mean_poincare {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) :
    (eLpNorm (fun z => value u z - torusMean ℓ (value2 u : FlatTorus n ℓ → ℝ))
      p.q (torusVolume n ℓ)).toReal ≤ ((n : ℝ) * ℓ) * ‖gradient u‖ := by
  classical
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let smoothValue : ℕ → FlatTorus n ℓ → ℝ :=
    fun k => periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ)
  let meanU : ℝ := torusMean ℓ (value2 u : FlatTorus n ℓ → ℝ)
  let meanSeq : ℕ → ℝ := fun k => torusMean ℓ (smoothValue k)
  letI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  let oneLp : ValueLp n ℓ p := Lp.const p.q μ 1
  obtain ⟨uSeq, hseq, hvalueTendsto, hgradientTendsto, hvalue2Tendsto⟩ :=
    exists_smooth_graph_approximation u
  have hmeanSeqEq (k : ℕ) :
      meanSeq k = torusMean ℓ (value2 (uSeq k) : FlatTorus n ℓ → ℝ) := by
    change torusMean ℓ (smoothValue k) = _
    exact torusMean_congr_ae ((hseq k).2.2).symm
  have hvalue2DiffTendsto : Tendsto
      (fun k => value2 (uSeq k) - value2 u) atTop (𝓝 (0 : ValueL2 n ℓ)) := by
    convert hvalue2Tendsto.sub_const (value2 u) using 1 <;> simp
  have hvalue2NormTendsto : Tendsto
      (fun k => ‖value2 (uSeq k) - value2 u‖) atTop (𝓝 (0 : ℝ)) := by
    have hnorm : Tendsto (fun k => ‖value2 (uSeq k) - value2 u‖) atTop
        (𝓝 ‖(0 : ValueL2 n ℓ)‖) := by
      convert tendsto_norm.comp hvalue2DiffTendsto using 1 <;> rfl
    simpa using hnorm
  let c : ℝ := (ℓ ^ n) ^ (-(1 / 2 : ℝ))
  have herrorTendsto : Tendsto
      (fun k => c * ‖value2 (uSeq k) - value2 u‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [c] using (tendsto_const_nhds.mul hvalue2NormTendsto)
  have hmeanErrorBound (k : ℕ) :
      |meanSeq k - meanU| ≤ c * ‖value2 (uSeq k) - value2 u‖ := by
    have h := graph_mean_bound (uSeq k - u)
    rw [torusMean_value2_sub] at h
    rw [← hmeanSeqEq k] at h
    rw [show value2 (uSeq k - u) = value2 (uSeq k) - value2 u from rfl] at h
    simpa [meanU, c] using h
  have hmeanErrorTendsto : Tendsto (fun k => meanSeq k - meanU) atTop (𝓝 (0 : ℝ)) := by
    have hlow : Tendsto (fun k => -(c * ‖value2 (uSeq k) - value2 u‖)) atTop
        (𝓝 (0 : ℝ)) := by simpa using herrorTendsto.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow herrorTendsto
      (fun k => (abs_le.mp (hmeanErrorBound k)).1)
      (fun k => (abs_le.mp (hmeanErrorBound k)).2)
  have hmeanTendsto : Tendsto meanSeq atTop (𝓝 meanU) := by
    have h := hmeanErrorTendsto.add_const meanU
    simpa [sub_add_cancel] using h
  let centeredSeq : ℕ → ValueLp n ℓ p :=
    fun k => value (uSeq k) - meanSeq k • oneLp
  let centeredLimit : ValueLp n ℓ p := value u - meanU • oneLp
  have hcenterTendsto : Tendsto centeredSeq atTop (𝓝 centeredLimit) := by
    dsimp [centeredSeq, centeredLimit]
    exact hvalueTendsto.sub (hmeanTendsto.smul tendsto_const_nhds)
  have hcenterNormTendsto : Tendsto (fun k => ‖centeredSeq k‖) atTop
      (𝓝 ‖centeredLimit‖) := tendsto_norm.comp hcenterTendsto
  have hgradientNormTendsto : Tendsto (fun k => ‖gradient (uSeq k)‖) atTop
      (𝓝 ‖gradient u‖) := by
    convert tendsto_norm.comp hgradientTendsto using 1 <;> rfl
  have hineq (k : ℕ) : ‖centeredSeq k‖ ≤ ((n : ℝ) * ℓ) * ‖gradient (uSeq k)‖ := by
    have hsmooth := smooth_torus_mean_poincare p
      (periodicSmooth_gradient u k).1
    have hcenterAE : (centeredSeq k : FlatTorus n ℓ → ℝ) =ᵐ[μ]
        (fun z => smoothValue k z - meanSeq k) := by
      have hsmul : (meanSeq k • (oneLp : ValueLp n ℓ p) : ValueLp n ℓ p) =ᵐ[μ]
          fun _ => meanSeq k := by
        have hone : (oneLp : ValueLp n ℓ p) =ᵐ[μ] fun _ => (1 : ℝ) := by
          change (↑↑(Lp.const p.q μ (1 : ℝ)) : FlatTorus n ℓ → ℝ) =ᵐ[μ] _
          exact Lp.coeFn_const p.q μ (1 : ℝ)
        filter_upwards [Lp.coeFn_smul (meanSeq k) oneLp, hone] with z hz hs
        calc
          ((meanSeq k • oneLp : ValueLp n ℓ p) : FlatTorus n ℓ → ℝ) z =
              (meanSeq k • (oneLp : ValueLp n ℓ p) : FlatTorus n ℓ → ℝ) z := hz
          _ = meanSeq k := by
            change meanSeq k * (oneLp : ValueLp n ℓ p) z = meanSeq k
            rw [hs]
            simp
      filter_upwards [Lp.coeFn_sub (value (uSeq k)) (meanSeq k • oneLp),
        hsmul, (hseq k).1] with z hsub hsmul hvalue
      have hsub' : (centeredSeq k : FlatTorus n ℓ → ℝ) z =
          value (uSeq k) z - (meanSeq k • oneLp) z := by
        simpa only [Pi.sub_apply] using hsub
      calc
        (centeredSeq k : FlatTorus n ℓ → ℝ) z =
            value (uSeq k) z - (meanSeq k • oneLp) z := hsub'
        _ = smoothValue k z - meanSeq k := by
          rw [hsmul]
          rw [hvalue]
    have hgradAE : (gradient (uSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
        periodicGradient ℓ (smoothValue k) := by
      filter_upwards [(hseq k).2.1] with z hgrad
      rw [hgrad]
      exact (congrFun (periodicSmooth_gradient u k).2 z).symm
    calc
      ‖centeredSeq k‖ = (eLpNorm
          (fun z => smoothValue k z - meanSeq k) p.q (torusVolume n ℓ)).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hcenterAE]
      _ ≤ ((n : ℝ) * ℓ) * (eLpNorm
          (periodicGradient ℓ (smoothValue k)) p.q (torusVolume n ℓ)).toReal := by
        simpa [smoothValue, meanSeq] using hsmooth
      _ = ((n : ℝ) * ℓ) * ‖gradient (uSeq k)‖ := by
        rw [Lp.norm_def, eLpNorm_congr_ae hgradAE]
  have hlimit : ‖centeredLimit‖ ≤ ((n : ℝ) * ℓ) * ‖gradient u‖ :=
    le_of_tendsto_of_tendsto' hcenterNormTendsto
      ((tendsto_const_nhds.mul hgradientNormTendsto)) hineq
  have hlimitAE : (centeredLimit : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (fun z => value u z - meanU) := by
    have hsmul : (meanU • (oneLp : ValueLp n ℓ p) : ValueLp n ℓ p) =ᵐ[μ]
        fun _ => meanU := by
      have hone : (oneLp : ValueLp n ℓ p) =ᵐ[μ] fun _ => (1 : ℝ) := by
        change (↑↑(Lp.const p.q μ (1 : ℝ)) : FlatTorus n ℓ → ℝ) =ᵐ[μ] _
        exact Lp.coeFn_const p.q μ (1 : ℝ)
      filter_upwards [Lp.coeFn_smul meanU oneLp, hone] with z hz hs
      calc
        ((meanU • oneLp : ValueLp n ℓ p) : FlatTorus n ℓ → ℝ) z =
            (meanU • (oneLp : ValueLp n ℓ p) : FlatTorus n ℓ → ℝ) z := hz
        _ = meanU := by
          change meanU * (oneLp : ValueLp n ℓ p) z = meanU
          rw [hs]
          simp
    filter_upwards [Lp.coeFn_sub (value u) (meanU • oneLp), hsmul] with z hsub hsmul
    have hsub' : (centeredLimit : FlatTorus n ℓ → ℝ) z =
        value u z - (meanU • oneLp) z := by
      simpa only [Pi.sub_apply] using hsub
    calc
      (centeredLimit : FlatTorus n ℓ → ℝ) z =
          value u z - (meanU • oneLp) z := hsub'
      _ = value u z - meanU := by rw [hsmul]
  have hnormLimit : ‖centeredLimit‖ =
      (eLpNorm (fun z => value u z - meanU) p.q (torusVolume n ℓ)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hlimitAE]
  rw [← hnormLimit]
  exact hlimit

theorem graph_value_norm_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) :
    ‖value u‖ ≤ ((n : ℝ) * ℓ) * ‖gradient u‖ +
      (ℓ ^ n) ^ (1 / p.val - (1 / 2 : ℝ)) * ‖value2 u‖ := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let m : ℝ := ℓ ^ n
  let mean : ℝ := torusMean ℓ (value2 u : FlatTorus n ℓ → ℝ)
  let oneLp : ValueLp n ℓ p := Lp.const p.q μ 1
  have hℓ : 0 < ℓ := Fact.out
  have hm : 0 < m := by dsimp [m]; exact pow_pos hℓ n
  have hμfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := hμfinite
  have hmass : μ.real Set.univ = m := by
    dsimp [μ, m, Measure.real]
    rw [torusVolume_univ, ENNReal.toReal_ofReal (by positivity : 0 ≤ ℓ ^ n)]
  have hμpos : 0 < μ Set.univ := by
    dsimp [μ]
    rw [torusVolume_univ]
    exact ENNReal.ofReal_pos.mpr (pow_pos hℓ n)
  have hμne : μ ≠ 0 := by
    intro hzero
    have hzeroUniv : μ Set.univ = 0 := by rw [hzero]; simp
    exact (ne_of_gt hμpos) hzeroUniv
  letI : NeZero μ := ⟨hμne⟩
  have hmeanBound : |mean| ≤ m ^ (-(1 / 2 : ℝ)) * ‖value2 u‖ := by
    simpa [mean, m] using graph_mean_bound u
  have hcenterMem : MemLp (fun z => value u z - mean) p.q μ :=
    (Lp.memLp (value u)).sub (memLp_const mean)
  have hconstMem : MemLp (fun _ : FlatTorus n ℓ => mean) p.q μ := memLp_const mean
  have hcenterBound :
      (eLpNorm (fun z => value u z - mean) p.q μ).toReal ≤
        ((n : ℝ) * ℓ) * ‖gradient u‖ := by
    simpa [mean, μ] using graph_mean_poincare u
  have hconstNorm : (eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ).toReal =
      |mean| * m ^ (1 / p.val) := by
    calc
      (eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ).toReal =
          ‖(Lp.const p.q μ mean : ValueLp n ℓ p)‖ := by
        symm
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const p.q μ mean)]
        rfl
      _ = |mean| * m ^ (1 / p.val) := by
        rw [Lp.norm_const p.q μ mean (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))]
        simp [hmass, Exponent.q_toReal, Real.norm_eq_abs]
  have htriangle : eLpNorm (value u : FlatTorus n ℓ → ℝ) p.q μ ≤
      eLpNorm (fun z => value u z - mean) p.q μ +
        eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ := by
    have hcenterMeas : AEStronglyMeasurable
        (fun z => value u z - mean) μ :=
      (Lp.aestronglyMeasurable (value u)).sub aestronglyMeasurable_const
    have hconstMeas : AEStronglyMeasurable
        (fun _ : FlatTorus n ℓ => mean) μ := aestronglyMeasurable_const
    have hadd := eLpNorm_add_le (p := p.q) hcenterMeas hconstMeas
      (Fact.out : 1 ≤ p.q)
    have hfun : (fun z => value u z) =ᵐ[μ]
        (fun z => (value u z - mean) + mean) := by
      filter_upwards with z
      ring
    rw [eLpNorm_congr_ae hfun]
    exact hadd
  have htriReal : (eLpNorm (value u : FlatTorus n ℓ → ℝ) p.q μ).toReal ≤
      (eLpNorm (fun z => value u z - mean) p.q μ).toReal +
        (eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ).toReal := by
    calc
      _ ≤ (eLpNorm (fun z => value u z - mean) p.q μ +
          eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨hcenterMem.eLpNorm_ne_top, hconstMem.eLpNorm_ne_top⟩) htriangle
      _ = _ := ENNReal.toReal_add hcenterMem.eLpNorm_ne_top hconstMem.eLpNorm_ne_top
  have hmeanTerm : |mean| * m ^ (1 / p.val) ≤
      (m ^ (1 / p.val - (1 / 2 : ℝ))) * ‖value2 u‖ := by
    calc
      |mean| * m ^ (1 / p.val) ≤
          (m ^ (-(1 / 2 : ℝ)) * ‖value2 u‖) * m ^ (1 / p.val) :=
        mul_le_mul_of_nonneg_right hmeanBound (Real.rpow_nonneg hm.le _)
      _ = ‖value2 u‖ * (m ^ (-(1 / 2 : ℝ)) * m ^ (1 / p.val)) := by ring
      _ = ‖value2 u‖ * m ^ (1 / p.val - (1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm]
        congr 2
        ring
      _ = m ^ (1 / p.val - (1 / 2 : ℝ)) * ‖value2 u‖ := by ring
  calc
    ‖value u‖ = (eLpNorm (value u : FlatTorus n ℓ → ℝ) p.q μ).toReal :=
      (Lp.norm_def (value u)).symm
    _ ≤ (eLpNorm (fun z => value u z - mean) p.q μ).toReal +
        (eLpNorm (fun _ : FlatTorus n ℓ => mean) p.q μ).toReal := htriReal
    _ ≤ ((n : ℝ) * ℓ) * ‖gradient u‖ +
        (m ^ (1 / p.val - (1 / 2 : ℝ))) * ‖value2 u‖ := by
      rw [hconstNorm]
      exact add_le_add hcenterBound hmeanTerm
    _ = _ := by rfl

end PParabolic.FunctionSpaces.Internal.Periodic
