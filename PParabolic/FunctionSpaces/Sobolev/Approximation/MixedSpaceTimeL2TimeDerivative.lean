/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.FunctionSpaces.Sobolev.Approximation.MixedSpaceTime
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution

/-! Mixed space-time smooth approximation with strong L² convergence of the time derivative. -/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Convolution Pointwise

namespace PParabolic.FunctionSpaces

set_option linter.style.haveILetI false in

/-- The mixed smooth approximation with a strong L² limit for its time
derivative. -/
theorem exists_smooth_mixed_space_time_approximation_L2_time
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        z.2 ∉ Icc a c → f z = 0)
    (hfcont : ContinuousOn f (D ×ˢ Ioo b T))
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    ∃ a c : ℝ, ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
      b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ×ˢ Icc a c) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
          - g z i) p.q (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z - g z)
        p.q (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (0, 1) - h z) 2
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ D ×ˢ Ioo b T → TendstoUniformlyOn v f atTop K := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict U
  have hUbd : Bornology.IsBounded U := hDb.prod (Metric.isBounded_Ioo b T)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUbd.measure_lt_top.ne
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨α, β, w, hba, hαβ, hβT, hws0, hval0, hcoord0, hgrad0, htime0, hunif0⟩ :=
    PParabolic.FunctionSpaces.exists_smooth_mixed_space_time_approximation p hD hDb b T hbt f g h M hM hf hg hh
      hfM hslices htsupport hfcont htime
  let F : PParabolic.Space n × ℝ → ℝ := U.indicator f
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := U.indicator g
  let H : PParabolic.Space n × ℝ → ℝ := U.indicator h
  have hf2U : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable M (by
    filter_upwards [hfM] with z hz
    simpa only [Real.norm_eq_abs] using hz)
  have hf1U : MemLp f 1 μ := hf2U.mono_exponent (by norm_num)
  have hF : MemLp F p.q volume := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hf
  have hF2 : MemLp F 2 volume := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hf2U
  have hF1 : MemLp F 1 volume := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hf1U
  have hG : MemLp G p.q volume := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hg
  have hH2 : MemLp H 2 volume := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hh
  have hH1 : MemLp H 1 volume :=
    (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 (hh.mono_exponent (by norm_num))
  have htimeMargin : 0 < min ((α - b) / 2) ((T - β) / 2) := by
    apply lt_min <;> positivity
  let margin : ℝ := min ((α - b) / 2) ((T - β) / 2)
  have hmargin : 0 < margin := by simpa [margin] using htimeMargin
  have hbMargin : b < α - margin := by
    dsimp [margin]
    have hm := min_le_left ((α - b) / 2) ((T - β) / 2)
    linarith
  have hMarginT : β + margin < T := by
    dsimp [margin]
    have hm := min_le_right ((α - b) / 2) ((T - β) / 2)
    linarith
  have hαMarginβ : α - margin < β + margin := by linarith
  have hwSupport (i : ℕ) : tsupport (w i) ⊆ U := by
    intro z hz
    have h := (hws0 i).2.2 hz
    exact ⟨h.1, ⟨lt_of_lt_of_le hba h.2.1, lt_of_le_of_lt h.2.2 hβT⟩⟩
  have hgradSupport (i : ℕ) :
      Function.support
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i)) ⊆ U := by
    intro z hz
    by_contra hzu
    have hnot : z ∉ tsupport (w i) := fun hs => hzu (hwSupport i hs)
    have hzero : fderiv ℝ (w i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    apply hz
    apply PiLp.ext
    intro j
    simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hzero]
  have htimeSupport (i : ℕ) :
      Function.support (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i)) ⊆ U := by
    intro z hz
    by_contra hzu
    have hnot : z ∉ tsupport (w i) := fun hs => hzu (hwSupport i hs)
    have hzero : fderiv ℝ (w i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    apply hz
    change fderiv ℝ (w i) z (0, 1) ≠ 0 at hz
    simp [hzero] at hz
  have hvalueNormEq (i : ℕ) (q : ℝ≥0∞) :
      eLpNorm (w i - F) q volume = eLpNorm (w i - f) q μ := by
    have heq : (fun z => w i z - F z) = U.indicator (fun z => w i z - f z) := by
      funext z
      by_cases hz : z ∈ U
      · simp [F, hz]
      · have hwz : w i z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hwSupport i hs))
        simp [F, hz, hwz]
    change eLpNorm (fun z => w i z - F z) q volume = _
    rw [heq]
    change eLpNorm (U.indicator (fun z => w i z - f z)) q volume =
      eLpNorm (fun z => w i z - f z) q (volume.restrict U)
    exact eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet
  have hgradNormEq (i : ℕ) :
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) - G) p.q volume =
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) - g) p.q μ := by
    have heq :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z - G z) =
          U.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z - g z) := by
      funext z
      by_cases hz : z ∈ U
      · simp [G, hz]
      · have hwz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z = 0 := by
          have hnot : z ∉ tsupport (w i) := fun hs => hz (hwSupport i hs)
          have hzero : fderiv ℝ (w i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
          apply PiLp.ext
          intro j
          simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hzero,
            zero_apply, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
        simp [G, hz, hwz]
    change eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z - G z)
      p.q volume = _
    rw [heq]
    change eLpNorm (U.indicator (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z - g z)) p.q volume =
      eLpNorm (fun z =>
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) z - g z)
        p.q (volume.restrict U)
    exact eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet
  have htimeNormEq (i : ℕ) :
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) - H) 1 volume =
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) - h) 1 μ := by
    have heq :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z - H z) =
          U.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z - h z) := by
      funext z
      by_cases hz : z ∈ U
      · simp [H, hz]
      · have hwz : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z = 0 := by
          have hnot : z ∉ tsupport (w i) := fun hs => hz (hwSupport i hs)
          have hzero : fderiv ℝ (w i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
          simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hzero]
        simp [H, hz, hwz]
    change eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z - H z)
      1 volume = _
    rw [heq]
    change eLpNorm (U.indicator (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z - h z)) 1 volume =
      eLpNorm (fun z =>
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z - h z)
        1 (volume.restrict U)
    exact eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet
  have hvalp : Tendsto (fun i => eLpNorm (w i - F) p.q volume) atTop (𝓝 0) := by
    apply hval0.congr
    intro i
    exact (hvalueNormEq i p.q).symm
  have hgradp : Tendsto (fun i =>
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) - G) p.q volume)
      atTop (𝓝 0) := by
    apply hgrad0.congr
    intro i
    exact (hgradNormEq i).symm
  have htime1 : Tendsto (fun i =>
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) - H) 1 volume)
      atTop (𝓝 0) := by
    apply htime0.congr
    intro i
    exact (htimeNormEq i).symm
  have hp1q : (1 : ℝ≥0∞) ≤ p.q := by exact Fact.out
  have hp2q : (2 : ℝ≥0∞) ≤ p.q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hvalueMem (i : ℕ) : AEStronglyMeasurable (w i - f) μ := by
    have hwi : MemLp (w i) p.q volume :=
      (hws0 i).1.continuous.memLp_of_hasCompactSupport (hws0 i).2.1
    have hwiμ : MemLp (w i) p.q μ := hwi.mono_measure Measure.restrict_le_self
    exact (hwiμ.sub hf).aestronglyMeasurable
  have hvalue2 : Tendsto (fun i => eLpNorm (w i - f) 2 μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.tendsto_eLpNorm_of_exponent_le hp2q (by
      have hpqReal : (2 : ℝ) ≤ p.q.toReal := by simpa [p.q_toReal] using hp.le
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hpqReal))
      hvalueMem hval0
  have hvalue1 : Tendsto (fun i => eLpNorm (w i - f) 1 μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.tendsto_eLpNorm_of_exponent_le hp1q (by
      have hpqReal : (1 : ℝ) ≤ p.q.toReal := by
        have htwo : (2 : ℝ) ≤ p.q.toReal := by simpa [p.q_toReal] using hp.le
        linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hpqReal))
      hvalueMem hval0
  have hval2 : Tendsto (fun i => eLpNorm (w i - F) 2 volume) atTop (𝓝 0) := by
    apply hvalue2.congr
    intro i
    exact (hvalueNormEq i 2).symm
  have hval1 : Tendsto (fun i => eLpNorm (w i - F) 1 volume) atTop (𝓝 0) := by
    apply hvalue1.congr
    intro i
    exact (hvalueNormEq i 1).symm
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by norm_num [pTwo, PParabolic.Exponent.q]
  have htime2 : MemLp H 2 volume := hH2
  have htime1Mem : MemLp H 1 volume := hH1
  have htime1Integral : Integrable H volume :=
    memLp_one_iff_integrable.mp htime1Mem
  have hgradMem (i : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i)) p.q volume := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hws0 i).1 (hws0 i).2.1 p.q volume)
  have hgradAmbientMem : MemLp G p.q volume := hG
  have hgradDiffMem (i : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w i) - G) p.q volume :=
    (hgradMem i).sub hgradAmbientMem
  have htimeDiffMem (i : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) - H) 1 volume := by
    have hderCont : Continuous
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i)) := by
      change Continuous (fun z => fderiv ℝ (w i) z (0, 1))
      exact ((hws0 i).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hderCompact : HasCompactSupport
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i)) := by
      change HasCompactSupport (fun z => fderiv ℝ (w i) z (0, 1))
      exact (hws0 i).2.1.fderiv_apply ℝ (0, 1)
    have hder : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i)) 1 volume :=
      hderCont.memLp_of_hasCompactSupport hderCompact
    exact hder.sub htime1Mem

  let K : CompactExhaustion {z // z ∈ U} := PParabolic.Analysis.openCompactExhaustion U hU
  let W : ℕ → Set (PParabolic.Space n × ℝ) := fun m => Subtype.val '' K m
  have hWcompact (m : ℕ) : IsCompact (W m) :=
    (K.isCompact m).image continuous_subtype_val
  have hWU (m : ℕ) : W m ⊆ U := by
    rintro z ⟨z', hz', rfl⟩
    exact z'.property
  choose η hη hηW using fun m : ℕ =>
    (hWcompact m).exists_cthickening_subset_open hU (hWU m)
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun m =>
    Metric.closedBall (0 : PParabolic.Space n × ℝ) (η m / 2) + W m
  have hCcompact (m : ℕ) : IsCompact (C m) := by
    dsimp [C]
    exact (isCompact_closedBall (0 : PParabolic.Space n × ℝ) (η m / 2)).add
      (hWcompact m)
  have hCsubset (m : ℕ) : C m ⊆ U := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    apply hηW m
    rw [Metric.mem_cthickening_iff]
    calc
      Metric.infEDist (x + y) (W m) ≤ edist (x + y) y :=
        Metric.infEDist_le_edist_of_mem hy
      _ = ENNReal.ofReal ‖x‖ := by simp [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal (η m) := ENNReal.ofReal_le_ofReal (by
        have hhalf : η m / 2 ≤ η m := by linarith [hη m]
        simpa [dist_zero_right] using (Metric.mem_closedBall.mp hx).trans hhalf)
  have hCuniform (m : ℕ) : UniformContinuousOn f (C m) :=
    (hCcompact m).uniformContinuousOn_of_continuous (hfcont.mono (hCsubset m))
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεpos (m : ℕ) : 0 < ε m := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
  choose δuc hδuc hδf using fun m : ℕ =>
    (Metric.uniformContinuousOn_iff.mp (hCuniform m)) (ε m / 2) (half_pos (hεpos m))
  have hδucpos (m : ℕ) : 0 < δuc m := hδuc m
  let s : ℕ → ℝ := fun m => min (η m / 2) (δuc m)
  have hspos (m : ℕ) : 0 < s m := by
    dsimp [s]
    exact lt_min (by linarith [hη m]) (hδucpos m)
  let r : ℕ → ℝ := fun m => min margin (s m) / ((m : ℝ) + 2)
  have hrpos (m : ℕ) : 0 < r m := by
    dsimp [r]
    exact div_pos (lt_min hmargin (hspos m)) (by positivity)
  have hrmargin (m : ℕ) : r m ≤ margin := by
    dsimp [r]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      min margin (s m) / ((m : ℝ) + 2) ≤ margin / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ margin := by
        rw [div_le_iff₀ (by positivity)]
        have hden : 1 ≤ (m : ℝ) + 2 := by linarith
        nlinarith [hmargin, hden]
  have hrs (m : ℕ) : r m < s m := by
    dsimp [r]
    have hmin : 0 < min margin (s m) := lt_min hmargin (hspos m)
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_lt_iff₀ (by positivity)]
    have hden : 1 < (m : ℝ) + 2 := by linarith
    nlinarith [min_le_right margin (s m), hmin, hden]
  have hrUpper (m : ℕ) : r m ≤ margin / ((m : ℝ) + 2) := by
    dsimp [r]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hupperlim : Tendsto (fun m : ℕ => margin / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp hden
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hbase.const_mul margin
  have hrlim : Tendsto r atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupperlim
      (fun m => le_of_lt (hrpos m)) hrUpper
  let τ : ℕ → {r : ℝ // 0 < r} := fun m => ⟨r m, hrpos m⟩
  let κ : ℕ → ℝ → ℝ := fun m =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ m)
  have hκcont (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ m) :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ m)
  have hκcompact (m : ℕ) : HasCompactSupport (κ m) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ m)
  have hκnonneg (m : ℕ) (t : ℝ) : 0 ≤ κ m t :=
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ m) t
  have hκmass (m : ℕ) : ∫ t, κ m t = 1 :=
    PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ m)
  have hκsupport (m : ℕ) : Function.support (κ m) = Ioo (-r m) (r m) := by
    simpa [κ, τ] using
      (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (τ m))
  have hκtsupport (m : ℕ) : tsupport (κ m) ⊆ Icc (-r m) (r m) := by
    change closure (Function.support (κ m)) ⊆ Icc (-r m) (r m)
    rw [hκsupport m]
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hκradius (m : ℕ) (t : ℝ) (ht : κ m t ≠ 0) : |t| ≤ r m := by
    have ht' : t ∈ Ioo (-r m) (r m) := by
      rw [← hκsupport m]
      exact ht
    exact abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hFprod : MemLp F p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hF
  have hGprod : MemLp G p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hG
  have hHprod : MemLp H pTwo.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [hpTwo, ← Measure.volume_eq_prod] using htime2
  have hconvF : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F - F) p.q volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) p hFprod
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    change Tendsto (fun m => eLpNorm
      (fun z => (∫ s : ℝ, κ m s * F (z.1, z.2 - s)) - F z) p.q
      ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
    exact ht
  have hconvG : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G - G) p.q volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) p hGprod
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    change Tendsto (fun m => eLpNorm
      (fun z => (∫ s : ℝ, κ m s • G (z.1, z.2 - s)) - G z) p.q
      ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
    exact ht
  have hconvH : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H - H) 2 volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) pTwo hHprod
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    change Tendsto (fun m => eLpNorm
      (fun z => (∫ s : ℝ, κ m s * H (z.1, z.2 - s)) - H z) 2
      ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
    simpa only [hpTwo, smul_eq_mul] using ht

  let V : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun m i =>
    PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) (w i)
  have hstage (m : ℕ) :
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (V m i) ∧ HasCompactSupport (V m i) ∧
        tsupport (V m i) ⊆
          (Prod.fst '' tsupport (w i)) ×ˢ Icc (α - r m) (β + r m)) ∧
      Tendsto (fun i => eLpNorm
        (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F) p.q volume)
        atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G) p.q volume)
        atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H) 2 volume)
        atTop (𝓝 0) := by
    simpa only [V] using
      (PParabolic.FunctionSpaces.Evolution.exists_smooth_fixed_timeKernel_approximation p D α β hαβ F H G w
        (r m) (hrpos m) (κ m) (hκcont m) (hκtsupport m) (hκnonneg m) (hκmass m)
        (fun i => (hws0 i).1) (fun i => (hws0 i).2.1) (fun i => (hws0 i).2.2)
        hF hF2 hF1 hG hH2 hH1 hvalp hval2 hval1 hgradp htime1)
  have hstageValue (m : ℕ) : Tendsto
      (fun i => eLpNorm
        (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F) p.q volume)
      atTop (𝓝 0) := (hstage m).2.1
  have hstageGradient (m : ℕ) : Tendsto
      (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G) p.q volume)
      atTop (𝓝 0) := (hstage m).2.2.1
  have hstageTime (m : ℕ) : Tendsto
      (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H) 2 volume)
      atTop (𝓝 0) := (hstage m).2.2.2
  have hεENN : Tendsto (fun m => ENNReal.ofReal (ε m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hεlim
  have hstageValueEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm
        (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F) p.q volume <
          ENNReal.ofReal (ε m) :=
    (hstageValue m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hstageGradientEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G) p.q volume <
          ENNReal.ofReal (ε m) :=
    (hstageGradient m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hstageTimeEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H) 2 volume <
          ENNReal.ofReal (ε m) :=
    (hstageTime m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hbaseUniformEvent (m : ℕ) : ∀ᶠ i in atTop,
      ∀ z ∈ C m, dist (f z) (w i z) < ε m / 2 := by
    have hu := hunif0 (C m) (hCcompact m) (hCsubset m)
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu (ε m / 2) (half_pos (hεpos m))] with i hi
    intro z hz
    simpa only [dist_comm] using hi z hz
  have hselect (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm
          (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F)
          p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
            PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G)
          p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
            PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H)
          2 volume < ENNReal.ofReal (ε m) ∧
      ∀ z ∈ C m, dist (f z) (w i z) < ε m / 2 := by
    filter_upwards [hstageValueEvent m, hstageGradientEvent m,
      hstageTimeEvent m, hbaseUniformEvent m] with i hv hg ht hu
    exact ⟨hv, hg, ht, hu⟩
  let N : ℕ → ℕ := fun m =>
    Classical.choose (Filter.eventually_atTop.1 (hselect m))
  let idx : ℕ → ℕ := fun m => max m (N m)
  have hidx (m : ℕ) :
      eLpNorm
          (V m (idx m) - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F)
          p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m (idx m)) -
            PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G)
          p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m (idx m)) -
            PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H)
          2 volume < ENNReal.ofReal (ε m) ∧
      ∀ z ∈ C m, dist (f z) (w (idx m) z) < ε m / 2 := by
    exact (Classical.choose_spec (Filter.eventually_atTop.1 (hselect m)))
      (idx m) (le_max_right _ _)
  have hidxge (m : ℕ) : m ≤ idx m := le_max_left _ _
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun m => V m (idx m)
  have hvprops (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v m) ∧
      HasCompactSupport (v m) ∧
      tsupport (v m) ⊆ D ×ˢ Icc (α - margin) (β + margin) := by
    obtain ⟨hv, hvc, hvs⟩ := (hstage m).1 (idx m)
    refine ⟨hv, hvc, ?_⟩
    intro z hz
    rcases hvs hz with ⟨hx, ht⟩
    rcases hx with ⟨z', hz', hfst⟩
    have hsource := (hws0 (idx m)).2.2 hz'
    refine ⟨hfst ▸ hsource.1, ?_⟩
    constructor
    · exact le_trans (by linarith [hrmargin m]) ht.1
    · exact le_trans ht.2 (by linarith [hrmargin m])
  have hstageValueError : Tendsto (fun m =>
      eLpNorm
        (v m - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F)
        p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).1
  have hstageGradientError : Tendsto (fun m =>
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G)
        p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).2.1
  have hstageTimeError : Tendsto (fun m =>
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H)
        2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).2.2.1
  have hconvFmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F) p.q volume := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) p hFprod
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    change MemLp (fun z => ∫ s : ℝ, κ m s * F (z.1, z.2 - s)) p.q
      ((volume : Measure (PParabolic.Space n)).prod volume)
    exact ht.1
  have hconvGmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G) p.q volume := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) p hGprod
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    unfold PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector
    rw [Measure.volume_eq_prod]
    exact ht.1
  have hconvHmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) H) 2 volume := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) pTwo hHprod
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    change MemLp (fun z => ∫ s : ℝ, κ m s * H (z.1, z.2 - s)) 2
      ((volume : Measure (PParabolic.Space n)).prod volume)
    simpa only [hpTwo, smul_eq_mul] using ht.1
  have hvMem (m : ℕ) : MemLp (v m) p.q volume :=
    (hvprops m).1.continuous.memLp_of_hasCompactSupport (hvprops m).2.1
  have hgradVMem (m : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m)) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hvprops m).1 (hvprops m).2.1 p.q volume
  have htimeVMem (m : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m)) 2 volume := by
    have hcont : Continuous
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m)) := by
      change Continuous (fun z => fderiv ℝ (v m) z (0, 1))
      exact ((hvprops m).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcompact : HasCompactSupport
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m)) := by
      change HasCompactSupport (fun z => fderiv ℝ (v m) z (0, 1))
      exact (hvprops m).2.1.fderiv_apply ℝ (0, 1)
    exact hcont.memLp_of_hasCompactSupport hcompact
  have hvalueGlobal : Tendsto (fun m => eLpNorm (v m - F) p.q volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (show (1 : ℝ≥0∞) ≤ p.q from Fact.out)
      (fun m => (hvMem m).sub (hconvFmem m) |>.aestronglyMeasurable)
      (fun m => (hconvFmem m).sub hF |>.aestronglyMeasurable)
      hstageValueError hconvF
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hgradientGlobal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - G) p.q volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (show (1 : ℝ≥0∞) ≤ p.q from Fact.out)
      (fun m => (hgradVMem m).sub (hconvGmem m) |>.aestronglyMeasurable)
      (fun m => (hconvGmem m).sub hG |>.aestronglyMeasurable)
      hstageGradientError hconvG
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have htimeGlobal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) - H) 2 volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (fun m => (htimeVMem m).sub (hconvHmem m) |>.aestronglyMeasurable)
      (fun m => (hconvHmem m).sub hH2 |>.aestronglyMeasurable)
      hstageTimeError hconvH
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hvalueFinal : Tendsto (fun m => eLpNorm (v m - f) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalueGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm (v m - f) p.q μ = eLpNorm (v m - F) p.q μ := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hUm] with z hz
        simp [F, hz]
      _ ≤ eLpNorm (v m - F) p.q volume := eLpNorm_restrict_le _ _ _ _
  have hgradientFinal : Tendsto (fun m =>
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - g) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradientGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - g) p.q μ =
        eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - G) p.q μ := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hUm] with z hz
        simp [G, hz]
      _ ≤ eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - G) p.q volume :=
        eLpNorm_restrict_le _ _ _ _
  have htimeFinal : Tendsto (fun m =>
      eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) - h) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htimeGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) - h) 2 μ =
        eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) - H) 2 μ := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hUm] with z hz
        simp [H, hz]
      _ ≤ eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v m) - H) 2 volume :=
        eLpNorm_restrict_le _ _ _ _
  have hkernelBall (m : ℕ) : Function.support (κ m) ⊆ Metric.ball (0 : ℝ) (s m) := by
    intro t ht
    have htI : t ∈ Ioo (-r m) (r m) := by
      rw [← hκsupport m]
      exact ht
    have htabs : |t| < r m := abs_lt.mpr ⟨htI.1, htI.2⟩
    have htNorm : ‖t‖ < r m := by simpa using htabs
    simpa only [Metric.mem_ball, dist_zero_right] using lt_trans htNorm (hrs m)
  have huniformOnW (m : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ W m) :
      dist (v m z) (f z) ≤ ε m := by
    have hzC : z ∈ C m := by
      refine ⟨0, ?_, z, hz, by simp⟩
      simp [Metric.mem_closedBall]
      exact div_nonneg (le_of_lt (hη m)) (by norm_num)
    have hlocal (t : ℝ) (ht : t ∈ Metric.ball z.2 (s m)) :
        dist (w (idx m) (z.1, t)) (f z) ≤ ε m := by
      let y : PParabolic.Space n × ℝ := (z.1, t)
      have hyC : y ∈ C m := by
        refine ⟨(0, t - z.2), ?_, z, hz, ?_⟩
        · apply Metric.mem_closedBall.mpr
          have hdist : dist t z.2 < s m := Metric.mem_ball.mp ht
          have hnorm : ‖((0 : PParabolic.Space n), t - z.2)‖ = dist t z.2 := by
            simp [dist_eq_norm]
          calc
            dist ((0 : PParabolic.Space n), t - z.2) 0 =
                ‖((0 : PParabolic.Space n), t - z.2)‖ := by rw [dist_zero_right]
            _ = dist t z.2 := hnorm
            _ ≤ η m / 2 := hdist.le.trans (min_le_left (η m / 2) (δuc m))
        · ext <;> simp [y, sub_add_cancel]
      have hyz : dist y z < δuc m := by
        have hdist : dist y z = dist t z.2 := by
          calc
            dist y z = ‖((0 : PParabolic.Space n), t - z.2)‖ := by
              have hpair : y - z = ((0 : PParabolic.Space n), t - z.2) := by
                ext <;> simp [y]
              rw [dist_eq_norm, hpair]
            _ = dist t z.2 := by simp [dist_eq_norm]
        rw [hdist]
        exact (Metric.mem_ball.mp ht).trans_le (min_le_right (η m / 2) (δuc m))
      have hbase := (hidx m).2.2.2 y hyC
      have hbase' : dist (w (idx m) y) (f y) < ε m / 2 := by
        simpa only [dist_comm] using hbase
      have hcont := hδf m y hyC z hzC hyz
      have hlt : dist (w (idx m) y) (f z) < ε m := by
        calc
          dist (w (idx m) y) (f z) ≤ dist (w (idx m) y) (f y) + dist (f y) (f z) :=
            dist_triangle _ _ _
          _ < ε m := by linarith
      exact hlt.le
    have hmeasure : AEStronglyMeasurable (fun t : ℝ => w (idx m) (z.1, t)) volume :=
      ((hws0 (idx m)).1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hconv := MeasureTheory.dist_convolution_le (μ := volume)
      (f := κ m) (x₀ := z.2) (R := s m) (ε := ε m) (z₀ := f z)
      (le_of_lt (hεpos m)) (hkernelBall m) (hκnonneg m) (hκmass m) hmeasure hlocal
    have heq :
        MeasureTheory.convolution (κ m) (fun t => w (idx m) (z.1, t))
          (ContinuousLinearMap.lsmul ℝ ℝ) volume z.2 = v m z := by
      simp [v, V, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution,
        MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    simpa only [heq] using hconv
  have huniform : ∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' →
      K' ⊆ U → TendstoUniformlyOn v f atTop K' := by
    intro K' hK' hK'U
    have hKsub : IsCompact
        ((fun z : K' => (⟨z.1, hK'U z.2⟩ : {z // z ∈ U})) '' Set.univ) := by
      haveI : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
      exact isCompact_univ.image
        (Continuous.subtype_mk continuous_subtype_val (fun z : K' => hK'U z.property))
    obtain ⟨m₀, hm₀⟩ := K.exists_superset_of_isCompact hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hεsmall : ∀ᶠ m in atTop, ε m < δ :=
      hεlim.eventually (isOpen_Iio.mem_nhds hδ)
    filter_upwards [eventually_ge_atTop m₀, hεsmall] with m hm₀m hmε
    intro z hz
    have hzK : (⟨z, hK'U hz⟩ : {z // z ∈ U}) ∈ K m := by
      apply K.subset hm₀m
      apply hm₀
      exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
    have hzW : z ∈ W m := ⟨⟨z, hK'U hz⟩, hzK, rfl⟩
    have hdist := huniformOnW m z hzW
    simpa only [dist_comm] using hdist.trans_lt hmε
  have hcoordFinal (i : Fin n) : Tendsto (fun m => eLpNorm
      (fun z => fderiv ℝ (v m) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradientFinal
      (fun _ => zero_le)
    intro m
    have hm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) - g) p.q μ :=
      ((hgradVMem m).restrict U).sub hg
    apply eLpNorm_mono ((hm.eval_piLp i).aestronglyMeasurable)
    intro z
    exact PiLp.norm_apply_le
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v m) z - g z) i
  have htimeFinal' : Tendsto (fun m =>
      eLpNorm (fun z => fderiv ℝ (v m) z (0, 1) - h z) 2 μ)
      atTop (𝓝 0) := by
    apply htimeFinal.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  refine ⟨α - margin, β + margin, v, hbMargin, hαMarginβ, hMarginT,
    hvprops, hvalueFinal, hcoordFinal, hgradientFinal, htimeFinal', huniform⟩

end PParabolic.FunctionSpaces

end
