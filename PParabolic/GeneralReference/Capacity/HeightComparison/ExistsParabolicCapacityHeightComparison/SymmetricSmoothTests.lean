/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions

import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.FunctionSpaces.Sobolev.Approximation.MixedSpaceTime
import PParabolic.FunctionSpaces.TimeDependent.TimeConvolution.SmoothProfiles
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Analysis.MeasureTheory.LpPowerLimits
import PParabolic.Analysis.MeasureTheory.TimeShears
import PParabolic.Analysis.MeasureTheory.ProbabilityAverages
import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution
import PParabolic.FunctionSpaces.TimeDependent.TimeConvolution.ProductLp
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Fixed-window symmetric smooth test data for the capacity-height comparison. -/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology Convolution Pointwise

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- Apply the checked
mixed approximation with an `L²` time derivative on the slab `(a,c)`, then view
its compactly supported functions as tests in `D × (b,∞)`. -/
theorem symmetric_smooth_tests_L2
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b a c : ℝ) (hba : b < a) (hac : a < c)
    (F L : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (M : ℝ) (hM : 0 ≤ M)
    (hF : MemLp F p.q (volume.restrict (D ×ˢ Ioo a c)))
    (hG : MemLp G p.q (volume.restrict (D ×ˢ Ioo a c)))
    (hL2 : MemLp L 2 (volume.restrict (D ×ˢ Ioo a c)))
    (_hLp : MemLp L p.q (volume.restrict (D ×ˢ Ioo a c)))
    (hFbound : ∀ z ∈ D ×ˢ Ioo a c, |F z| ≤ M)
    (hFcont : ContinuousOn F (D ×ˢ univ))
    (_hLcont : ContinuousOn L (D ×ˢ univ))
    (_hderiv : ∀ x ∈ D, ∀ t,
      HasDerivAt (fun r => F (x,r)) (L (x,t)) t)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => F (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hsupport : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      (∀ x ∈ D, ∀ t, t ∉ Icc α β →
        F (x,t) = 0 ∧ G (x,t) = 0 ∧ L (x,t) = 0))
    (hweak : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo a c →
      (∫ z in D ×ˢ Ioo a c,
        F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in D ×ˢ Ioo a c, L z * φ z)) :
    let U := D ×ˢ Ioi b
    let Q := D ×ˢ Ioo a c
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      ∃ α' β' : ℝ, a < α' ∧ α' < β' ∧ β' < c ∧
        (∀ j, tsupport (ψ j).val ⊆ D ×ˢ Icc α' β') ∧
        (∀ j, MemLp
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val)
          2 (volume.restrict Q)) ∧
        (∀ j, MemLp
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val)
          p.q (volume.restrict Q)) ∧
        Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - F z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (ψ j).val z - G z) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (ψ j).val z - L z) 2 (volume.restrict Q)) atTop (𝓝 0) ∧
        (∀ W, IsCompact W → W ⊆ Q →
          TendstoUniformlyOn (fun j => (ψ j).val) F atTop W) := by
  classical
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a c
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hQbd : Bornology.IsBounded Q := hDb.prod (Metric.isBounded_Ioo a c)
  let this : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbd.measure_lt_top.ne
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hFboundAE : ∀ᵐ z ∂μ, |F z| ≤ M := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact hFbound z hz
  have hFtwo : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable M (by
    filter_upwards [hFboundAE] with z hz
    simpa only [Real.norm_eq_abs] using hz)
  have hFone : MemLp F 1 μ := hFtwo.mono_exponent (by norm_num)
  have hGone : MemLp G 1 μ := hG.mono_exponent (by
    rw [PParabolic.Exponent.q]
    exact (ENNReal.one_le_ofReal).2 (by linarith [p.one_lt]))
  have hLone : MemLp L 1 μ := hL2.mono_exponent (by norm_num)
  let F₀ : PParabolic.Space n × ℝ → ℝ := Q.indicator F
  let G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := Q.indicator G
  let L₀ : PParabolic.Space n × ℝ → ℝ := Q.indicator L
  have hF₀p : MemLp F₀ p.q volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hF
  have hF₀two : MemLp F₀ 2 volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hFtwo
  have hF₀one : MemLp F₀ 1 volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hFone
  have hG₀p : MemLp G₀ p.q volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hG
  have hG₀one : MemLp G₀ 1 volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hGone
  have hL₀two : MemLp L₀ 2 volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hL2
  have hL₀one : MemLp L₀ 1 volume := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hLone
  have htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, F z * fderiv ℝ φ z (0, 1) ∂μ) =
        -(∫ z, L z * φ z ∂μ) := by
    intro φ hφ hcφ hsφ
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using
      hweak φ hφ hcφ hsφ
  have hFcont' : ContinuousOn F Q := hFcont.mono (by
    rintro z ⟨hx, ht⟩
    exact ⟨hx, mem_univ _⟩)
  have hFsupport : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      ∀ᵐ z ∂μ, z.2 ∉ Icc α β → F z = 0 := by
    obtain ⟨α, β, hα, hαβ, hβ, hs⟩ := hsupport
    refine ⟨α, β, hα, hαβ, hβ, ?_⟩
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    intro ht
    exact (hs z.1 hz.1 z.2 ht).1
  obtain ⟨α, β, v, hα, hαβ, hβ, hreg, hvalueQ, hcoord, hgradQ,
      htimeQ, huniform⟩ :=
    PParabolic.FunctionSpaces.exists_smooth_mixed_space_time_approximation
      p hD hDb a c hac F G L M hM hF hG hL2 hFboundAE hslices hFsupport
      hFcont' htime
  have hvQ (i : ℕ) : tsupport (v i) ⊆ Q := by
    intro z hz
    have hs := (hreg i).2.2 hz
    exact ⟨hs.1, hα.trans_le hs.2.1, hs.2.2.trans_lt hβ⟩
  let F₀' : PParabolic.Space n × ℝ → ℝ := Q.indicator F
  let G₀' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := Q.indicator G
  let L₀' : PParabolic.Space n × ℝ → ℝ := Q.indicator L
  have hvalueNormEq (i : ℕ) (q : ℝ≥0∞) :
      eLpNorm (v i - F₀') q volume = eLpNorm (v i - F) q μ := by
    have heq : (fun z => v i z - F₀' z) = Q.indicator (fun z => v i z - F z) := by
      funext z
      by_cases hz : z ∈ Q
      · simp [F₀', hz]
      · have hvz : v i z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hvQ i hs))
        simp [F₀', hz, hvz]
    change eLpNorm (fun z => v i z - F₀' z) q volume = _
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
    rfl
  have hgradSupport (i : ℕ) :
      Function.support (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i)) ⊆ Q := by
    intro z hz
    by_contra hzQ
    have hnot : z ∉ tsupport (v i) := fun hs => hzQ (hvQ i hs)
    have hzero : fderiv ℝ (v i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    apply hz
    apply PiLp.ext
    intro j
    simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hzero]
  have htimeSupport (i : ℕ) :
      Function.support (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i)) ⊆ Q := by
    intro z hz
    by_contra hzQ
    have hnot : z ∉ tsupport (v i) := fun hs => hzQ (hvQ i hs)
    have hzero : fderiv ℝ (v i) z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    apply hz
    change fderiv ℝ (v i) z (0, 1) ≠ 0 at hz
    simp [hzero] at hz
  have hgradNormEq (i : ℕ) :
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - G₀')
          p.q volume =
        eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - G)
          p.q μ := by
    have heq :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) z - G₀' z) =
          Q.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) z - G z) := by
      funext z
      by_cases hz : z ∈ Q
      · simp [G₀', hz]
      · have hgzero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) z = 0 := by
          have hnot : z ∉ tsupport (v i) := fun hs => hz (hvQ i hs)
          have hderiv : fderiv ℝ (v i) z = 0 :=
            fderiv_of_notMem_tsupport ℝ hnot
          apply PiLp.ext
          intro j
          simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hderiv]
        simp [G₀', hz, hgzero]
    calc
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - G₀')
          p.q volume =
          eLpNorm (Q.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) z - G z))
            p.q volume := by
              exact congrArg (fun f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n =>
                eLpNorm f p.q volume) heq
      _ = eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - G)
          p.q (volume.restrict Q) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
          rfl
      _ = _ := rfl
  have htimeNormEq (i : ℕ) :
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - L₀')
          1 volume =
        eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - L)
          1 μ := by
    have heq :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) z - L₀' z) =
          Q.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) z - L z) := by
      funext z
      by_cases hz : z ∈ Q
      · simp [L₀', hz]
      · have htzero : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) z = 0 := by
          have hnot : z ∉ tsupport (v i) := fun hs => hz (hvQ i hs)
          have hderiv : fderiv ℝ (v i) z = 0 :=
            fderiv_of_notMem_tsupport ℝ hnot
          change fderiv ℝ (v i) z (0, 1) = 0
          rw [hderiv]
          simp
        simp [L₀', hz, htzero]
    calc
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - L₀')
          1 volume =
          eLpNorm (Q.indicator (fun z =>
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) z - L z))
            1 volume := by
              exact congrArg (fun f : PParabolic.Space n × ℝ → ℝ =>
                eLpNorm f 1 volume) heq
      _ = eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - L)
          1 (volume.restrict Q) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
          rfl
      _ = _ := rfl
  have hvalueP : Tendsto (fun i => eLpNorm (v i - F₀') p.q volume) atTop (𝓝 0) := by
    apply hvalueQ.congr
    intro i
    exact (hvalueNormEq i p.q).symm
  have hgradP : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - G₀') p.q volume)
      atTop (𝓝 0) := by
    apply hgradQ.congr
    intro i
    exact (hgradNormEq i).symm
  have htimeOne : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - L₀') 1 volume)
      atTop (𝓝 0) := by
    apply htimeQ.congr
    intro i
    exact (htimeNormEq i).symm
  have hvalueMem (i : ℕ) : AEStronglyMeasurable (v i - F) μ := by
    have hvi : MemLp (v i) p.q volume :=
      (hreg i).1.continuous.memLp_of_hasCompactSupport (hreg i).2.1
    have hviμ : MemLp (v i) p.q μ := hvi.mono_measure Measure.restrict_le_self
    exact (hviμ.sub hF).aestronglyMeasurable
  have hp2q : (2 : ℝ≥0∞) ≤ p.q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hp1q : (1 : ℝ≥0∞) ≤ p.q := Fact.out
  have hvalueTwoQ : Tendsto (fun i => eLpNorm (v i - F) 2 μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.tendsto_eLpNorm_of_exponent_le hp2q (by
      rw [PParabolic.Exponent.q_toReal]
      have hlt : 1 / p.val < 1 / 2 :=
        one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hp
      exact sub_nonneg.mpr hlt.le) hvalueMem hvalueQ
  have hvalueOneQ : Tendsto (fun i => eLpNorm (v i - F) 1 μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.tendsto_eLpNorm_of_exponent_le hp1q (by
      have hpqReal : (1 : ℝ) ≤ p.q.toReal := by
        have htwo : (2 : ℝ) ≤ p.q.toReal := by simpa [p.q_toReal] using hp.le
        linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hpqReal))
      hvalueMem hvalueQ
  have hvalueTwo : Tendsto (fun i => eLpNorm (v i - F₀') 2 volume) atTop (𝓝 0) := by
    apply hvalueTwoQ.congr
    intro i
    exact (hvalueNormEq i 2).symm
  have hvalueOne : Tendsto (fun i => eLpNorm (v i - F₀') 1 volume) atTop (𝓝 0) := by
    apply hvalueOneQ.congr
    intro i
    exact (hvalueNormEq i 1).symm
  have hFprod : MemLp F₀' p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hF₀p
  have hFtwoProd : MemLp F₀' 2 ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hF₀two
  have hFoneProd : MemLp F₀' 1 ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hF₀one
  have hGprod : MemLp G₀' p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hG₀p
  have hLtwoProd : MemLp L₀' 2 ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hL₀two
  have hLoneProd : MemLp L₀' 1 ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hL₀one
  have hFoneInt : Integrable F₀' volume := memLp_one_iff_integrable.mp hF₀one
  have hGoneInt : Integrable G₀' volume := memLp_one_iff_integrable.mp hG₀one
  have hLoneInt : Integrable L₀' volume := memLp_one_iff_integrable.mp hL₀one
  have hFprodInt : Integrable F₀' ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hFoneInt
  have hGprodInt : Integrable G₀' ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hGoneInt
  have hLprodInt : Integrable L₀' ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hLoneInt
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by norm_num [pTwo, PParabolic.Exponent.q]
  let margin : ℝ := min ((α - a) / 2) ((c - β) / 2)
  have hmargin : 0 < margin := by
    dsimp [margin]
    exact lt_min (by linarith) (by linarith)
  have haMargin : a < α - margin := by
    dsimp [margin]
    have hm : min ((α - a) / 2) ((c - β) / 2) ≤ (α - a) / 2 := min_le_left _ _
    linarith
  have hMarginC : β + margin < c := by
    dsimp [margin]
    have hm : min ((α - a) / 2) ((c - β) / 2) ≤ (c - β) / 2 := min_le_right _ _
    linarith
  have hmarginβ : α - margin < β + margin := by linarith
  let r : ℕ → ℝ := fun m => margin / ((m : ℝ) + 1)
  have hrpos (m : ℕ) : 0 < r m := by positivity
  have hrle (m : ℕ) : r m ≤ margin := by
    dsimp [r]
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (Nat.le_add_left 1 m)
    calc
      margin / ((m : ℝ) + 1) ≤ margin / 1 := by gcongr
      _ = margin := by ring
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul margin)
  let τ : ℕ → {s : ℝ // 0 < s} := fun m => ⟨r m, hrpos m⟩
  let κ : ℕ → ℝ → ℝ := fun m =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ m)
  have hκcont (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ m) :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ m)
  have hκcompact (m : ℕ) : HasCompactSupport (κ m) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ m)
  have hκnonneg (m : ℕ) (s : ℝ) : 0 ≤ κ m s :=
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ m) s
  have hκmass (m : ℕ) : ∫ s, κ m s = 1 :=
    PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ m)
  have hκsupport (m : ℕ) : Function.support (κ m) = Ioo (-r m) (r m) := by
    simpa [κ, τ] using PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (τ m)
  have hκtsupport (m : ℕ) : tsupport (κ m) ⊆ Icc (-r m) (r m) := by
    change closure (Function.support (κ m)) ⊆ Icc (-r m) (r m)
    rw [hκsupport m]
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hκradius (m : ℕ) (s : ℝ) (hs : κ m s ≠ 0) : |s| ≤ r m := by
    have hs' : s ∈ Ioo (-r m) (r m) := by rw [← hκsupport m]; exact hs
    exact abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hconvF : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀' - F₀') p.q volume) atTop (𝓝 0) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) p hFprod
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    have h' : Tendsto (fun m => eLpNorm
        (fun z => (∫ s, κ m s • F₀' (z.1,z.2-s)) - F₀' z) p.q
          ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0) := by
      simpa [τ, κ] using h
    change Tendsto (fun m => eLpNorm
      (fun z => (∫ s, κ m s * F₀' (z.1,z.2-s)) - F₀' z) p.q
        ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
    exact h'
  have hconvG : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀' - G₀') p.q volume) atTop (𝓝 0) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) p hGprod
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    have h' : Tendsto (fun m => eLpNorm
        (fun z => (∫ s, κ m s • G₀' (z.1,z.2-s)) - G₀' z) p.q
          ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0) := by
      simpa [τ, κ] using h
    change Tendsto (fun m => eLpNorm
      (fun z => (∫ s, κ m s • G₀' (z.1,z.2-s)) - G₀' z) p.q
        ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
    exact h'
  have hconvL : Tendsto (fun m => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀' - L₀') 2 volume) atTop (𝓝 0) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (PParabolic.Space n)) pTwo
      (by simpa only [← hpTwo] using hLtwoProd)
      (fun m => (hκcont m).continuous) hκcompact hκnonneg hκmass hrlim hκradius
    have h' : Tendsto (fun m => eLpNorm
        (fun z => (∫ s, κ m s • L₀' (z.1,z.2-s)) - L₀' z) pTwo.q
          ((volume : Measure (PParabolic.Space n)).prod volume))
        atTop (𝓝 0) := by simpa [τ, κ] using h
    have h'' : Tendsto (fun m => eLpNorm
        (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀' - L₀') pTwo.q volume) atTop (𝓝 0) := by
      change Tendsto (fun m => eLpNorm
        (fun z => (∫ s, κ m s * L₀' (z.1,z.2-s)) - L₀' z) pTwo.q
          ((volume : Measure (PParabolic.Space n)).prod volume)) atTop (𝓝 0)
      exact h'
    simpa only [hpTwo] using h''
  let V : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun m i =>
    PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) (v i)
  have hstage (m : ℕ) :
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (V m i) ∧ HasCompactSupport (V m i) ∧
        tsupport (V m i) ⊆
          (Prod.fst '' tsupport (v i)) ×ˢ Icc (α - r m) (β + r m)) ∧
      Tendsto (fun i => eLpNorm
        (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume) atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume) atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume) atTop (𝓝 0) := by
    simpa only [V] using
      (PParabolic.FunctionSpaces.Evolution.exists_smooth_fixed_timeKernel_approximation
        p D α β hαβ F₀' L₀' G₀' v (r m) (hrpos m) (κ m) (hκcont m)
        (hκtsupport m) (hκnonneg m) (hκmass m)
        (fun i => (hreg i).1) (fun i => (hreg i).2.1) (fun i => (hreg i).2.2)
        hF₀p hF₀two hF₀one hG₀p hL₀two hL₀one hvalueP hvalueTwo hvalueOne
        hgradP htimeOne)
  have hstageVal (m : ℕ) : Tendsto (fun i => eLpNorm
      (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume) atTop (𝓝 0) :=
    (hstage m).2.1
  have hstageGrad (m : ℕ) : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume) atTop (𝓝 0) :=
    (hstage m).2.2.1
  have hstageTime (m : ℕ) : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume) atTop (𝓝 0) :=
    (hstage m).2.2.2
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεpos (m : ℕ) : 0 < ε m := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
  have hεENN : Tendsto (fun m => ENNReal.ofReal (ε m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hεlim
  have hstageValEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume <
        ENNReal.ofReal (ε m) :=
    (hstageVal m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hstageGradEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume < ENNReal.ofReal (ε m) :=
    (hstageGrad m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hstageTimeEvent (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume < ENNReal.ofReal (ε m) :=
    (hstageTime m).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos m)))
  have hselect (m : ℕ) : ∀ᶠ i in atTop,
      eLpNorm (V m i - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume <
        ENNReal.ofReal (ε m) ∧
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume < ENNReal.ofReal (ε m) := by
    filter_upwards [hstageValEvent m, hstageGradEvent m, hstageTimeEvent m] with i hv hg ht
    exact ⟨hv, hg, ht⟩
  let N : ℕ → ℕ := fun m => Classical.choose (Filter.eventually_atTop.1 (hselect m))
  let idx : ℕ → ℕ := fun m => max m (N m)
  have hidx (m : ℕ) :
      eLpNorm (V m (idx m) - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume <
        ENNReal.ofReal (ε m) ∧
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V m (idx m)) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume < ENNReal.ofReal (ε m) ∧
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V m (idx m)) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume < ENNReal.ofReal (ε m) := by
    exact (Classical.choose_spec (Filter.eventually_atTop.1 (hselect m)))
      (idx m) (le_max_right _ _)
  have hidxge (m : ℕ) : m ≤ idx m := le_max_left _ _
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun m => V m (idx m)
  have hwprops (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w m) ∧ HasCompactSupport (w m) ∧
      tsupport (w m) ⊆ D ×ˢ Icc (α - margin) (β + margin) := by
    obtain ⟨hcont, hcpt, hsupp⟩ := (hstage m).1 (idx m)
    refine ⟨hcont, hcpt, ?_⟩
    intro z hz
    rcases hsupp hz with ⟨hx, ht⟩
    rcases hx with ⟨z', hz', hfst⟩
    have hsource := (hreg (idx m)).2.2 hz'
    have hgapLo : α - margin ≤ α - r m := by linarith [hrle m]
    have hgapHi : β + r m ≤ β + margin := by linarith [hrle m]
    refine ⟨hfst ▸ hsource.1, ?_, ?_⟩
    · exact hgapLo.trans ht.1
    · exact ht.2.trans hgapHi
  have hstageValError : Tendsto (fun m => eLpNorm
      (w m - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).1
  have hstageGradError : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).2.1
  have hstageTimeError : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro m
    exact le_of_lt (hidx m).2.2
  have hconvFmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) F₀') p.q volume := by
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) p hFprod
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    convert hm.1 using 1 <;> rfl
  have hconvGmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector (κ m) G₀') p.q volume := by
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) p hGprod
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    convert hm.1 using 1 <;> rfl
  have hconvLmem (m : ℕ) : MemLp
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') 2 volume := by
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      (volume : Measure (PParabolic.Space n)) pTwo (by simpa only [← hpTwo] using hLtwoProd)
      (hκcont m).continuous (hκcompact m) (hκnonneg m) (hκmass m)
    have hmem : MemLp (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (κ m) L₀') pTwo.q volume := by
      convert hm.1 using 1 <;> rfl
    simpa only [hpTwo] using hmem
  have hwmem (m : ℕ) : MemLp (w m) p.q volume :=
    (hwprops m).1.continuous.memLp_of_hasCompactSupport (hwprops m).2.1
  have hgradWmem (m : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m)) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hwprops m).1 (hwprops m).2.1 p.q volume
  have htimeWmem (m : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m)) 2 volume := by
    have hcont : Continuous
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m)) := by
      change Continuous (fun z => fderiv ℝ (w m) z (0, 1))
      exact (hwprops m).1.continuous_fderiv (by norm_num) |>.clm_apply continuous_const
    have hcompact : HasCompactSupport
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m)) := by
      change HasCompactSupport (fun z => fderiv ℝ (w m) z (0, 1))
      exact (hwprops m).2.1.fderiv_apply ℝ (0, 1)
    exact hcont.memLp_of_hasCompactSupport hcompact
  have hvalueGlobal : Tendsto (fun m => eLpNorm (w m - F₀') p.q volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (show (1 : ℝ≥0∞) ≤ p.q from Fact.out)
      (fun m => (hwmem m).sub (hconvFmem m) |>.aestronglyMeasurable)
      (fun m => (hconvFmem m).sub hF₀p |>.aestronglyMeasurable)
      hstageValError hconvF
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hgradientGlobal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) - G₀') p.q volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (show (1 : ℝ≥0∞) ≤ p.q from Fact.out)
      (fun m => (hgradWmem m).sub (hconvGmem m) |>.aestronglyMeasurable)
      (fun m => (hconvGmem m).sub hG₀p |>.aestronglyMeasurable)
      hstageGradError hconvG
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have htimeGlobal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) - L₀') 2 volume)
      atTop (𝓝 0) := by
    have hsum := PParabolic.FunctionSpaces.tendsto_eLpNorm_add_of_aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (fun m => (htimeWmem m).sub (hconvLmem m) |>.aestronglyMeasurable)
      (fun m => (hconvLmem m).sub hL₀two |>.aestronglyMeasurable)
      hstageTimeError hconvL
    apply hsum.congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hvalueFinal : Tendsto (fun m => eLpNorm (w m - F) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalueGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm (w m - F) p.q μ = eLpNorm (w m - F₀') p.q μ := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hQmeas] with z hz
        simp [F₀', hz]
      _ ≤ eLpNorm (w m - F₀') p.q volume := eLpNorm_restrict_le _ _ _ _
  have hgradientFinal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) - G) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradientGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) - G)
          p.q μ = eLpNorm
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) - G₀') p.q μ := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem hQmeas] with z hz
          simp [G₀', hz]
      _ ≤ eLpNorm
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) - G₀')
          p.q volume := eLpNorm_restrict_le _ _ _ _
  have htimeFinal : Tendsto (fun m => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) - L) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htimeGlobal
      (fun _ => zero_le)
    intro m
    calc
      eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) - L) 2 μ =
          eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) - L₀')
            2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem hQmeas] with z hz
          simp [L₀', hz]
      _ ≤ eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) - L₀')
          2 volume := eLpNorm_restrict_le _ _ _ _
  have hQU : Q ⊆ U := by
    rintro z ⟨hx, ht⟩
    exact ⟨hx, hba.trans ht.1⟩
  have hwQ (m : ℕ) : tsupport (w m) ⊆ Q := by
    intro z hz
    rcases (hwprops m).2.2 hz with ⟨hx, ht⟩
    exact ⟨hx, ⟨lt_of_lt_of_le haMargin ht.1,
      lt_of_le_of_lt ht.2 hMarginC⟩⟩
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun m =>
    ⟨w m, (hwprops m).1, (hwprops m).2.1, (hwQ m).trans hQU⟩
  have huniformFinal : ∀ W, IsCompact W → W ⊆ Q →
      TendstoUniformlyOn (fun m => w m) F atTop W := by
    intro W hW hWQ
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨η, hη, hηW⟩ := hW.exists_cthickening_subset_open hQopen hWQ
    let C : Set (PParabolic.Space n × ℝ) :=
      Metric.closedBall (0 : PParabolic.Space n × ℝ) (η / 2) + W
    have hCc : IsCompact C := by
      dsimp [C]
      exact (isCompact_closedBall (0 : PParabolic.Space n × ℝ) (η / 2)).add hW
    have hCW : C ⊆ Q := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      apply hηW
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist (x + y) W ≤ edist (x + y) y :=
          Metric.infEDist_le_edist_of_mem hy
        _ = ENNReal.ofReal ‖x‖ := by simp [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by
          have hhalf : η / 2 ≤ η := by linarith [hη]
          simpa [dist_zero_right] using (Metric.mem_closedBall.mp hx).trans hhalf)
    have hFuc : UniformContinuousOn F C :=
      hCc.uniformContinuousOn_of_continuous (hFcont'.mono hCW)
    obtain ⟨δuc, hδuc, hFclose⟩ :=
      (Metric.uniformContinuousOn_iff.mp hFuc) (δ / 4) (by linarith [hδ])
    let s : ℝ := min (η / 2) δuc
    have hs : 0 < s := by dsimp [s]; exact lt_min (by linarith [hη]) hδuc
    have hbase : TendstoUniformlyOn v F atTop C := huniform C hCc hCW
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp hbase) (δ / 4) (by linarith [hδ]))
    have hrsmall : ∀ᶠ m in atTop, r m < s :=
      hrlim.eventually (isOpen_Iio.mem_nhds hs)
    filter_upwards [eventually_ge_atTop i₀, hrsmall] with m hm hmr
    intro z hz
    have hzC : z ∈ C := by
      refine ⟨0, ?_, z, hz, by simp⟩
      apply Metric.mem_closedBall.mpr
      simpa only [dist_self] using (le_of_lt (show 0 < η / 2 by linarith [hη]))
    have hkernelBall : Function.support (κ m) ⊆ Metric.ball (0 : ℝ) s := by
      intro t ht
      have htI : t ∈ Ioo (-r m) (r m) := by rw [← hκsupport m]; exact ht
      have htabs : |t| < r m := abs_lt.mpr ⟨htI.1, htI.2⟩
      simpa [Metric.mem_ball, dist_zero_right] using lt_trans htabs hmr
    have hlocal (t : ℝ) (ht : t ∈ Metric.ball z.2 s) :
        dist (v (idx m) (z.1, t)) (F z) ≤ δ / 2 := by
      let y : PParabolic.Space n × ℝ := (z.1, t)
      have hyC : y ∈ C := by
        refine ⟨(0, t - z.2), ?_, z, hz, ?_⟩
        · apply Metric.mem_closedBall.mpr
          have hdist : dist t z.2 < s := Metric.mem_ball.mp ht
          have hnorm : ‖((0 : PParabolic.Space n), t - z.2)‖ = dist t z.2 := by
            simp [dist_eq_norm]
          calc
            dist ((0 : PParabolic.Space n), t - z.2) 0 =
                ‖((0 : PParabolic.Space n), t - z.2)‖ := by rw [dist_zero_right]
            _ = dist t z.2 := hnorm
            _ ≤ η / 2 := hdist.le.trans (min_le_left (η / 2) δuc)
        · ext <;> simp [y, sub_add_cancel]
      have hyz : dist y z < δuc := by
        have hdist : dist y z = dist t z.2 := by
          calc
            dist y z = ‖((0 : PParabolic.Space n), t - z.2)‖ := by
              have hpair : y - z = ((0 : PParabolic.Space n), t - z.2) := by
                apply Prod.ext
                · simp [y]
                · simp [y]
              rw [dist_eq_norm, hpair]
            _ = dist t z.2 := by simp [dist_eq_norm]
        rw [hdist]
        exact (Metric.mem_ball.mp ht).trans_le (min_le_right _ _)
      have hvclose := hi₀ (idx m) (hm.trans (hidxge m)) y hyC
      have hvclose' : dist (v (idx m) y) (F y) < δ / 4 := by
        simpa only [dist_comm] using hvclose
      have hFclose' := hFclose y hyC z hzC hyz
      have hlocal' : dist (v (idx m) y) (F z) < δ / 2 := by
        calc
        dist (v (idx m) y) (F z) ≤ dist (v (idx m) y) (F y) + dist (F y) (F z) :=
          dist_triangle _ _ _
        _ < δ / 2 := by linarith
      exact hlocal'.le
    have hmeas : AEStronglyMeasurable (fun t : ℝ => v (idx m) (z.1, t)) volume :=
      (((hreg (idx m)).1.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    have hconv := MeasureTheory.dist_convolution_le (μ := volume) (f := κ m)
      (x₀ := z.2) (R := s) (ε := δ / 2) (z₀ := F z) (by linarith [hδ]) hkernelBall
      (hκnonneg m) (hκmass m) hmeas hlocal
    have heq : MeasureTheory.convolution (κ m)
        (fun t => v (idx m) (z.1, t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.2 = w m z := by
      simp [w, V, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution, MeasureTheory.convolution,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hconv' : dist (F z) (w m z) ≤ δ / 2 := by
      calc
        dist (F z) (w m z) = dist (F z)
            (MeasureTheory.convolution (κ m)
              (fun t => v (idx m) (z.1, t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.2) := by
              rw [heq]
        _ = dist (MeasureTheory.convolution (κ m)
              (fun t => v (idx m) (z.1, t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.2)
              (F z) := dist_comm _ _
        _ ≤ δ / 2 := hconv
    exact lt_of_le_of_lt hconv' (by linarith [hδ])
  refine ⟨ψ, α - margin, β + margin, haMargin, hmarginβ, hMarginC,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (hwprops m).2.2
  · intro m
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
      (hwprops m).1 (hwprops m).2.1 2 μ
  · intro m
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hwprops m).1 (hwprops m).2.1 p.q μ
  · change Tendsto (fun m => eLpNorm (fun z => w m z - F z) p.q μ) atTop (𝓝 0)
    exact hvalueFinal
  · change Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (w m) z - G z)
      p.q μ) atTop (𝓝 0)
    exact hgradientFinal
  · change Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w m) z - L z)
      2 μ) atTop (𝓝 0)
    exact htimeFinal
  · exact huniformFinal

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
