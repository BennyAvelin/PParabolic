/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.GeneralReference.ContinuationMeasure

import PParabolic.FunctionSpaces.TimeDependent.ForwardExponential
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.FixedCrossEnergy
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.CrossEnergyCutoff
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.CrossEnergySlab
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricTerminalCutoff
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
import PParabolic.Comparison.DifferenceEnergy.L2Sections
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization

/-! Source-height cross-energy absorption for the parabolic capacity comparison. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory Set Filter
open PParabolic.Internal.TierC
open PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- The literal
height difference has global (L^p) membership, its canonical height bound,
and a common initial zero strip. -/
private theorem source_height_q_data {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    MemLp (potentialDifference p d lambda hlambda.1) p.q
      (volume.restrict (continuationDomain d)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ continuationDomain d,
      |potentialDifference p d lambda hlambda.1 z| ≤ M) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ z ∈ d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + η),
      potentialDifference p d lambda hlambda.1 z = 0) := by
  classical
  let U : Set (Space n × ℝ) := continuationDomain d
  let dOne : GeneralReference.CapacityDatum n := unitHeightDatum d
  let dLambda : GeneralReference.CapacityDatum n :=
    lowerHeightDatum d lambda hlambda.1
  let POne : Space n × ℝ → ℝ := unitHeightPotential p d
  let PLambda : Space n × ℝ → ℝ :=
    lowerHeightPotential p d lambda hlambda.1
  let q : Space n × ℝ → ℝ := potentialDifference p d lambda hlambda.1
  let μx : Measure (Space n) := volume.restrict d.domain.carrier
  let ν : Measure ℝ := volume.restrict (Ioi d.bottom)
  have hUprod : μx.prod ν = volume.restrict U := by
    change (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
      volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  haveI : IsFiniteMeasure μx :=
    isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨uOne, huOne, _hsOne, hweakOne, hnonnegOne, hboundOne,
      hzeroOne, hstripOne, _hoffOne⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dOne.domain dOne.bottom (GeneralReference.compactObstacle dOne)
  obtain ⟨uLambda, huLambda, _hsLambda, hweakLambda, hnonnegLambda,
      hboundLambda, hzeroLambda, hstripLambda, _hoffLambda⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dLambda.domain dLambda.bottom (GeneralReference.compactObstacle dLambda)
  have hUOne : GeneralReference.continuation dOne.domain dOne.bottom = U := by
    ext z
    simp [U, dOne, GeneralReference.continuation]
  have hULambda : GeneralReference.continuation dLambda.domain dLambda.bottom = U := by
    ext z
    simp [U, dLambda, GeneralReference.continuation]
  have hOneCan (z : U) : uOne z.val = POne z.val := by
    have hzOne : z.val ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      rw [hUOne]
      exact z.property
    have h := congrArg EReal.toReal (huOne ⟨z.val, hzOne⟩)
    simpa [POne, unitHeightPotential, PParabolic.GeneralReference.compactBalayageToReal, hzOne] using h
  have hLambdaCan (z : U) : uLambda z.val = PLambda z.val := by
    have hzLambda : z.val ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      rw [hULambda]
      exact z.property
    have h := congrArg EReal.toReal
      (huLambda ⟨z.val, hzLambda⟩)
    simpa [PLambda, lowerHeightPotential, PParabolic.GeneralReference.compactBalayageToReal, hzLambda] using h
  have hRangeOne : ∀ z, (GeneralReference.compactObstacle dOne).function z ≤ 1 := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dOne, hz]
  have hRangeLambda : ∀ z,
      (GeneralReference.compactObstacle dLambda).function z ≤ lambda := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dLambda, hz, hlambda.1.le]
  have hPRangeOne : ∀ z ∈ U, 0 ≤ POne z ∧ POne z ≤ 1 := by
    intro z hz
    have hz' : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [U, dOne, GeneralReference.continuation] using hz
    let z' : GeneralReference.continuation dOne.domain dOne.bottom := ⟨z, hz'⟩
    have hcan := hOneCan ⟨z, hz⟩
    exact ⟨hcan ▸ hnonnegOne z hz', hcan ▸ hboundOne 1 hRangeOne z hz'⟩
  have hPRangeLambda : ∀ z ∈ U, 0 ≤ PLambda z ∧ PLambda z ≤ lambda := by
    intro z hz
    have hz' : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [U, dLambda, GeneralReference.continuation] using hz
    have hcan := hLambdaCan ⟨z, hz⟩
    exact ⟨hcan ▸ hnonnegLambda z hz', hcan ▸ hboundLambda lambda hRangeLambda z hz'⟩
  have hqBound : ∀ z ∈ U, |q z| ≤ lambda := by
    intro z hz
    have h1 := hPRangeOne z hz
    have hL := hPRangeLambda z hz
    have hmul0 : 0 ≤ lambda * POne z := mul_nonneg hlambda.1.le h1.1
    have hmul1 : lambda * POne z ≤ lambda := by
      nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr h1.2)]
    have hqabs : |lambda * POne z - PLambda z| ≤ lambda := by
      apply abs_le.mpr
      constructor <;> nlinarith [hmul0, hmul1, hL.1, hL.2]
    simpa [q, POne, PLambda, potentialDifference] using hqabs
  rcases hzeroOne with ⟨_hmeasOne, ⟨wOne, hwOne, hvalOne⟩, _hinitOne⟩
  rcases hzeroLambda with ⟨_hmeasLambda, ⟨wLambda, hwLambda, hvalLambda⟩,
    _hinitLambda⟩
  let wq : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
    fun t => lambda • wOne t - wLambda t
  let Lval : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 →L[ℝ]
      Lp ℝ p.q μx :=
    (WithLp.fstL p.q ℝ _ _).comp
      (FunctionSpaces.zeroTraceGraph p d.domain.geometry.1).subtypeL
  have hwq : MemLp wq p.q ν := (hwOne.const_smul lambda).sub hwLambda
  have hqSections : ∀ᵐ t ∂ν,
      ((wq t).val.fst : Space n → ℝ) =ᵐ[μx] fun x => q (x,t) := by
    filter_upwards [hvalOne, hvalLambda, ae_restrict_mem measurableSet_Ioi] with
      t hOne hLambda ht
    filter_upwards [Lp.coeFn_sub (lambda • (wOne t).val.fst) (wLambda t).val.fst,
      Lp.coeFn_smul lambda (wOne t).val.fst, hOne, hLambda,
      ae_restrict_mem d.domain.geometry.1.measurableSet] with
      x hsub hsm hOneX hLambdaX hx
    change (lambda • (wOne t).val.fst - (wLambda t).val.fst) x = q (x,t)
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply]
    have hx : (x,t) ∈ U := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx, ht⟩
    have hOneEq : uOne (x,t) = POne (x,t) := hOneCan ⟨(x,t), hx⟩
    have hLambdaEq : uLambda (x,t) = PLambda (x,t) := hLambdaCan ⟨(x,t), hx⟩
    rw [hOneX, hLambdaX, hOneEq, hLambdaEq]
    rfl
  have hqMeas : AEStronglyMeasurable q (volume.restrict U) := by
    have hUmeas : MeasurableSet U := by
      change MeasurableSet (d.domain.carrier ×ˢ Ioi d.bottom)
      exact d.domain.geometry.1.measurableSet.prod measurableSet_Ioi
    have hweakOneU : AEStronglyMeasurable uOne (volume.restrict U) := by
      simpa only [hUOne] using hweakOne.1.1
    have hweakLambdaU : AEStronglyMeasurable uLambda (volume.restrict U) := by
      simpa only [hULambda] using hweakLambda.1.1
    have hrep : AEStronglyMeasurable (fun z => lambda * uOne z - uLambda z)
        (volume.restrict U) := (hweakOneU.const_smul lambda).sub hweakLambdaU
    have hrepEq : (fun z => lambda * uOne z - uLambda z) =ᵐ[volume.restrict U] q := by
      filter_upwards [ae_restrict_mem hUmeas] with z hz
      have h1 := hOneCan ⟨z, hz⟩
      have hL := hLambdaCan ⟨z, hz⟩
      simp only [q, potentialDifference]
      rw [h1, hL]
    exact hrep.congr hrepEq
  have hqMeasProd : AEStronglyMeasurable q (μx.prod ν) := by
    rw [hUprod]
    exact hqMeas
  have hWv : MemLp (fun t => (wq t).val.fst) p.q ν := Lval.comp_memLp' hwq
  have hqNorm : eLpNorm q p.q (μx.prod ν) =
      eLpNorm (fun t => (wq t).val.fst) p.q ν :=
    PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      hqMeasProd (fun t => (wq t).val.fst) hqSections
  have hqMemProd : MemLp q p.q (μx.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, hqNorm]
    exact hWv.eLpNorm_lt_top
  have hqMem : MemLp q p.q (volume.restrict U) := by
    rw [← hUprod]
    exact hqMemProd
  obtain ⟨εOne, hεOne, hstripOne⟩ := hstripOne
  obtain ⟨εLambda, hεLambda, hstripLambda⟩ := hstripLambda
  refine ⟨?_, ⟨lambda, hlambda.1.le, ?_⟩, ?_⟩
  · simpa [q, U, potentialDifference, continuationDomain] using hqMem
  · intro z hz
    exact hqBound z (by simpa [U, continuationDomain] using hz)
  · refine ⟨min εOne εLambda, lt_min hεOne hεLambda, ?_⟩
    intro z hz
    have hzOne : z ∈ spaceTimeCylinder dOne.domain.carrier dOne.bottom
        (dOne.bottom + εOne) := by
      change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom (d.bottom + min εOne εLambda) at hz
      simp only [spaceTimeCylinder, dOne] at ⊢
      exact ⟨hz.1, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 (by
        linarith [min_le_left εOne εLambda])⟩⟩
    have hzLambda : z ∈ spaceTimeCylinder dLambda.domain.carrier dLambda.bottom
        (dLambda.bottom + εLambda) := by
      change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom (d.bottom + min εOne εLambda) at hz
      simp only [spaceTimeCylinder, dLambda] at ⊢
      exact ⟨hz.1, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 (by
        linarith [min_le_right εOne εLambda])⟩⟩
    have h1 : uOne z = 0 := hstripOne z hzOne
    have hL : uLambda z = 0 := hstripLambda z hzLambda
    have hzU : z ∈ U := by
      change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
      exact ⟨hz.1, hz.2.1⟩
    change lambda * POne z - PLambda z = 0
    rw [← hOneCan ⟨z, hzU⟩, ← hLambdaCan ⟨z, hzU⟩, h1, hL]
    ring

/-- On each fixed finite
slab, the explicit dissipation remainder tends to zero with the regularization
scale. -/
private theorem source_height_r_tendsto_zero {n : ℕ}
    (p : Exponent) (hp : 2 < p.val) (D : Set (Space n))
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (b a c : ℝ) (hba : b < a) (_hac : a < c)
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q p.q (volume.restrict (D ×ˢ Ioi b)))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (B : ℝ)
    (hweight : ∀ t, max 0 (-deriv θ t) ≤ B) :
    Tendsto (fun τ : ℝ => collarErrorIntegral D a c θ q
      (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let U : Set (Space n × ℝ) := D ×ˢ Ioi b
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let μQ : Measure (Space n × ℝ) := volume.restrict Q
  have hQU : Q ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx, hba.trans ht.1⟩
  have hQfinite : IsFiniteMeasure μQ := by
    dsimp [μQ, Q]
    apply isFiniteMeasure_restrict.mpr
    exact (hDb.prod (Metric.isBounded_Ioo a c)).measure_lt_top.ne
  letI : IsFiniteMeasure μQ := hQfinite
  have h2p : (2 : ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q]
    have h := ENNReal.ofReal_le_ofReal hp.le
    simpa using h
  obtain ⟨havgMem, havg⟩ :=
    PParabolic.FunctionSpaces.Evolution.tendsto_forwardExponentialAverage_on_future p D b hD q hq
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have havgQ : Tendsto (fun τ : ℝ => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) p.q μQ) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds havg
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [] with τ
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hQU)
  have hfmem (τ : ℝ) (hτ : 0 < τ) :
      MemLp (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) p.q μQ := by
    have hqQ : MemLp q p.q μQ :=
      hq.mono_measure (Measure.restrict_mono_set volume hQU)
    have hvQ : MemLp (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) p.q μQ :=
      (havgMem τ hτ).mono_measure (Measure.restrict_mono_set volume hQU)
    exact hvQ.sub hqQ
  have hEmbedConst : μQ Set.univ ^
      (1 / (2 : ℝ≥0∞).toReal - 1 / p.q.toReal) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · rw [Exponent.q_toReal]
      norm_num
      have hh : 1 / p.val ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp.le
      norm_num at hh
      exact hh
    · exact measure_ne_top μQ Set.univ
  have hdiff2 : Tendsto (fun τ : ℝ => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ) l (𝓝 0) := by
    have hupper : Tendsto (fun τ : ℝ =>
        eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) p.q μQ *
          μQ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.q.toReal)) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const havgQ (Or.inr hEmbedConst)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2p
        (hfmem τ hτ).aestronglyMeasurable
  have hdiff2Real : Tendsto (fun τ : ℝ =>
      (eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal) l (𝓝 0) := by
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdiff2
  have hdiffsq : Tendsto (fun τ : ℝ =>
      (eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal ^ 2) l (𝓝 0) := by
    simpa using hdiff2Real.pow 2
  have hRnonneg : ∀ τ : ℝ, 0 ≤ collarErrorIntegral D a c θ q
      (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) := by
    intro τ
    simp only [collarErrorIntegral]
    apply mul_nonneg (by norm_num)
    apply integral_nonneg
    intro z
    exact mul_nonneg (le_max_left 0 _) (sq_nonneg _)
  have hRle (τ : ℝ) (hτ : 0 < τ) :
      collarErrorIntegral D a c θ q
          (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) ≤
        (B / 2) * (eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal ^ 2 := by
    let f : Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q
    have hf : MemLp f 2 μQ := (hfmem τ hτ).mono_exponent h2p
    have hpow : MemLp (fun z => ‖f z‖ ^ (2 : ℝ)) 1 μQ := by
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using
        hf.norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hsqMem : MemLp (fun z => f z ^ 2) 1 μQ := by
      convert hpow using 1
      ext z
      simp [Real.norm_eq_abs, sq_abs]
    have hsqInt : Integrable (fun z => f z ^ 2) μQ :=
      memLp_one_iff_integrable.mp hsqMem
    have hnormsq : (eLpNorm f 2 μQ).toReal ^ 2 = ∫ z, f z ^ 2 ∂μQ := by
      rw [← Lp.norm_toLp f hf]
      simpa [Real.norm_eq_abs, sq_abs] using
        PParabolic.Comparison.Internal.norm_sq_toLp_two μQ hf
    have hweightMeas : AEStronglyMeasurable
        (fun z => max 0 (-deriv θ z.2)) μQ := by
      have hcont : Continuous (fun z : Space n × ℝ => max 0 (-deriv θ z.2)) :=
        continuous_const.max (continuous_neg.comp
          ((hθ.continuous_deriv (by norm_num)).comp continuous_snd))
      exact hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hright : Integrable (fun z => B * f z ^ 2) μQ := hsqInt.const_mul B
    have hleft : Integrable (fun z => max 0 (-deriv θ z.2) * f z ^ 2) μQ := by
      apply hright.mono'
      · have hsqAEM : AEStronglyMeasurable (fun z => f z ^ 2) μQ := by
          exact (continuous_id.pow 2).comp_aestronglyMeasurable
            hf.aestronglyMeasurable
        exact hweightMeas.mul hsqAEM
      · filter_upwards [] with z
        change |max 0 (-deriv θ z.2) * f z ^ 2| ≤ B * f z ^ 2
        rw [abs_of_nonneg (mul_nonneg (le_max_left 0 _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hweight z.2) (sq_nonneg _)
    have hweightInt :
        (∫ z, max 0 (-deriv θ z.2) * f z ^ 2 ∂μQ) ≤
          B * ∫ z, f z ^ 2 ∂μQ := by
      calc
        _ ≤ ∫ z, B * f z ^ 2 ∂μQ :=
          integral_mono_ae hleft hright (Eventually.of_forall fun z => by
            exact mul_le_mul_of_nonneg_right (hweight z.2) (sq_nonneg _))
        _ = B * ∫ z, f z ^ 2 ∂μQ := integral_const_mul _ _
    have hweightInt' :
        (∫ z in Q, max 0 (-deriv θ z.2) * f z ^ 2) ≤
          B * (eLpNorm f 2 μQ).toReal ^ 2 := by
      simpa [μQ, hnormsq] using hweightInt
    have hweightInt'' :
        (∫ z in Q, max 0 (-deriv θ z.2) *
          (q z - PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q z) ^ 2) ≤
          B * (eLpNorm f 2 μQ).toReal ^ 2 := by
      calc
        _ = ∫ z in Q, max 0 (-deriv θ z.2) * f z ^ 2 := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp [f]
          ring
        _ ≤ _ := hweightInt'
    change (1 / 2) * ∫ z in Q, max 0 (-deriv θ z.2) *
        (q z - PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q z) ^ 2 ≤ _
    calc
      (1 / 2) * ∫ z in Q,
          max 0 (-deriv θ z.2) * (q z - PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q z) ^ 2 ≤
        (1 / 2) * (B * (eLpNorm f 2 μQ).toReal ^ 2) := by
          exact mul_le_mul_of_nonneg_left hweightInt'' (by norm_num)
      _ = (B / 2) * (eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal ^ 2 := by
        dsimp [f]
        ring
  have hRupper : Tendsto (fun τ : ℝ =>
      (B / 2) * (eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal ^ 2)
      l (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ => (B / 2) * r ^ 2) 0 :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have hh : Tendsto (fun τ : ℝ => (fun r : ℝ => (B / 2) * r ^ 2)
        ((eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q - q) 2 μQ).toReal))
        l (𝓝 ((B / 2) * (0 : ℝ) ^ 2)) := hcont.tendsto.comp hdiff2Real
    simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRupper
  · exact Eventually.of_forall hRnonneg
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hRle τ hτ

/-- The shared vector
average has the same global (L^p) limit as its fixed coherent-gradient
input. -/
private theorem source_height_w_tendsto {n : ℕ}
    (p : Exponent) (D : Set (Space n)) (b : ℝ) (hD : MeasurableSet D)
    (lambda : ℝ) (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hJOne : MemLp JOne p.q (volume.restrict (D ×ˢ Ioi b)))
    (hJLambda : MemLp JLambda p.q (volume.restrict (D ×ˢ Ioi b))) :
    (∀ τ : ℝ, 0 < τ →
      MemLp (fun z => lambda • PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne z -
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda z) p.q
        (volume.restrict (D ×ˢ Ioi b))) ∧
    Tendsto (fun τ : ℝ => eLpNorm
      (fun z => lambda • PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne z -
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda z -
        (lambda • JOne z - JLambda z)) p.q
      (volume.restrict (D ×ˢ Ioi b))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ : Measure (Space n × ℝ) := volume.restrict (D ×ˢ Ioi b)
  obtain ⟨hAOne, hlimOne⟩ :=
    PParabolic.FunctionSpaces.Evolution.tendsto_forwardExponentialAverage_on_future p D b hD JOne hJOne
  obtain ⟨hALambda, hlimLambda⟩ :=
    PParabolic.FunctionSpaces.Evolution.tendsto_forwardExponentialAverage_on_future p D b hD JLambda hJLambda
  constructor
  · intro τ hτ
    exact (hAOne τ hτ).const_smul lambda |>.sub (hALambda τ hτ)
  · let AOne : ℝ → Space n × ℝ → HilbertVec n :=
      fun τ => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne
    let ALambda : ℝ → Space n × ℝ → HilbertVec n :=
      fun τ => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda
    let HOne : ℝ → Space n × ℝ → HilbertVec n := fun τ z => AOne τ z - JOne z
    let HLambda : ℝ → Space n × ℝ → HilbertVec n := fun τ z => ALambda τ z - JLambda z
    have hright : Tendsto (fun τ : ℝ =>
        ‖lambda‖ₑ * eLpNorm (AOne τ - JOne) p.q μ +
          eLpNorm (ALambda τ - JLambda) p.q μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hconst : ‖lambda‖ₑ ≠ ∞ := enorm_ne_top
      have hOne' : Tendsto (fun τ : ℝ => ‖lambda‖ₑ * eLpNorm (AOne τ - JOne) p.q μ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [AOne, μ, mul_comm] using
          ENNReal.Tendsto.mul_const hlimOne (Or.inr hconst)
      have hLambda' : Tendsto (fun τ : ℝ => eLpNorm (ALambda τ - JLambda) p.q μ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [ALambda, μ] using hlimLambda
      simpa using hOne'.add hLambda'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      calc
        eLpNorm (fun z => lambda • AOne τ z - ALambda τ z -
            (lambda • JOne z - JLambda z)) p.q μ =
          eLpNorm (fun z => lambda • HOne τ z - HLambda τ z) p.q μ := by
            apply eLpNorm_congr_ae
            filter_upwards [] with z
            simp only [HOne, HLambda, smul_sub]
            abel
        _ ≤ eLpNorm (fun z => lambda • HOne τ z) p.q μ +
              eLpNorm (HLambda τ) p.q μ := by
            exact eLpNorm_sub_le p.q_one_lt.le
        _ ≤ ‖lambda‖ₑ * eLpNorm (HOne τ) p.q μ +
              eLpNorm (HLambda τ) p.q μ := by
            exact add_le_add (eLpNorm_const_smul_le (c := lambda)
              (f := HOne τ) (p := p.q) (μ := μ)) le_rfl

/-- One sufficiently
large literal cutoff has nonnegative limiting flux, after the regularization
scale has first gone to zero on its finite slab. -/
private theorem source_height_fixed_cutoff_nonneg {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)))
    (m : ℕ) (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hcut :
      crossEnergyCutoffPairingSlab d.domain.carrier d.bottom m ⊆
          continuationDomain d ∧
      d.compactSet ⊆ crossEnergyCutoffPairingSlab d.domain.carrier d.bottom m ∧
      HasCompactSupport (timeCutoff d.bottom m) ∧
      ContDiff ℝ (⊤ : ℕ∞) (timeCutoff d.bottom m) ∧
      tsupport (timeCutoff d.bottom m) ⊆ Ioo a c ∧
      (∀ t, 0 ≤ timeCutoff d.bottom m t ∧
        timeCutoff d.bottom m t ≤ 1) ∧
      (∀ t ∈ Prod.snd '' d.compactSet,
        timeCutoff d.bottom m t = 1))
    (η₀ : ℝ)
    (hqzero : ∀ z ∈ d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + η₀),
      potentialDifference p d lambda hlambda.1 z = 0)
    (hlower : ∀ t, d.bottom < t →
      0 < deriv (timeCutoff d.bottom m) t → t < d.bottom + η₀)
    (B : ℝ)
    (hweight : ∀ t,
      negativeTimeCutoffDerivative d.bottom m t ≤ B)
    (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hCohOne : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d) (unitHeightPotential p d) JOne)
    (hCohLambda : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d)
      (lowerHeightPotential p d lambda hlambda.1) JLambda)
    (hJOne : MemLp JOne p.q (volume.restrict (continuationDomain d)))
    (hJLambda : MemLp JLambda p.q (volume.restrict (continuationDomain d)))
    (hS0 : Tendsto (fun τ : ℝ => sourcePairing hn p hp d lambda τ hlambda.1)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    0 ≤ ∫ z, inner ℝ
      ((-lambda) • Equation.pFlux p (JOne z) + Equation.pFlux p (JLambda z))
      ((timeCutoff d.bottom m z.2) •
        (lambda • JOne z - JLambda z)) ∂volume.restrict (continuationDomain d) := by
  classical
  let D : Set (Space n) := d.domain.carrier
  let U : Set (Space n × ℝ) := continuationDomain d
  let Q : Set (Space n × ℝ) := crossEnergyCutoffPairingSlab D d.bottom m
  let θ : ℝ → ℝ := timeCutoff d.bottom m
  let q : Space n × ℝ → ℝ := potentialDifference p d lambda hlambda.1
  let a₀ : ℝ := d.bottom + cutoffWidth m / 2
  let c₀ : ℝ := upperRampStart d.bottom m + 2
  let W₀ : Space n × ℝ → HilbertVec n := fun z => lambda • JOne z - JLambda z
  let F : Space n × ℝ → HilbertVec n := fun z =>
    (-lambda) • Equation.pFlux p (JOne z) + Equation.pFlux p (JLambda z)
  let Vτ : ℝ → Space n × ℝ → HilbertVec n := fun τ z =>
    θ z.2 • regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda z
  let V₀ : Space n × ℝ → HilbertVec n := fun z => θ z.2 • W₀ z
  have hD : MeasurableSet D := d.domain.geometry.1.measurableSet
  have hDb : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hQset : Q = D ×ˢ Ioo a₀ c₀ := by
    ext z
    simp [Q, crossEnergyCutoffPairingSlab, D, a₀, c₀,
      cutoffWidth, upperRampStart]
  have hθc : HasCompactSupport θ := by simpa [θ] using hcut.2.2.1
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := by simpa [θ] using hcut.2.2.2.1
  have hθsupp : tsupport θ ⊆ Ioo a c := by simpa [θ] using hcut.2.2.2.2.1
  have hθbounds : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1 := by simpa [θ] using hcut.2.2.2.2.2.1
  have hθK : ∀ z ∈ d.compactSet, θ z.2 = 1 := by
    intro z hz
    exact hcut.2.2.2.2.2.2 z.2 ⟨z, hz, rfl⟩
  have hKQ : d.compactSet ⊆ D ×ˢ Ioo a c := by
    intro z hz
    have hzQ : z ∈ Q := hcut.2.1 hz
    have hzD : z.1 ∈ D := hzQ.1
    refine ⟨hzD, ?_⟩
    have hts : z.2 ∈ tsupport θ :=
      subset_tsupport θ (Function.mem_support.mpr (by rw [hθK z hz]; norm_num))
    exact hθsupp hts
  obtain ⟨hq, hcap, hstrip⟩ :=
    source_height_q_data hn p hp d lambda hlambda
  have hzero : ∀ z ∈ D ×ˢ Ioo a c, 0 < deriv θ z.2 → q z = 0 := by
    intro z hz hder
    have htB : d.bottom < z.2 := hba.trans hz.2.1
    have htup := hlower z.2 htB hder
    exact hqzero z ⟨hz.1, ⟨htB, htup⟩⟩
  have hthetaNonneg : ∀ t, 0 ≤ θ t := fun t => (hθbounds t).1
  have hDiss (τ : ℝ) (hτ : 0 < τ) :
      crossEnergyCutoffDissipationIntegral D a c θ τ q
          (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) ≤
        collarErrorIntegral D a c θ q
          (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) := by
    simpa [D, Q, a₀, c₀, q, θ, hQset] using
      source_height_cutoff_dissipation p hp D hD hDb
        d.bottom a c τ hba hac hτ q hq hcap θ hθ hθc hθsupp
        hthetaNonneg hzero
  have hRlim : Tendsto (fun τ : ℝ =>
      collarErrorIntegral D a c θ q
        (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply source_height_r_tendsto_zero p hp D hD hDb d.bottom a c
      hba hac q hq θ hθ B hweight
  have hthetaTop : MemLp (fun z : Space n × ℝ => θ z.2) ∞
      (volume.restrict U) := by
    apply memLp_top_of_bound
      ((hθ.continuous.comp continuous_snd).aestronglyMeasurable) 1
    filter_upwards [] with z
    change ‖θ z.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hθbounds z.2).1]
    exact (hθbounds z.2).2
  letI : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hUset : U = D ×ˢ Ioi d.bottom := by
    ext z
    simp [U, D, GeneralReference.continuation]
  have hthetaTop' : MemLp (fun z : Space n × ℝ => θ z.2) ∞
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa [U, hUset] using hthetaTop
  have hJOne' : MemLp JOne p.q (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa [U, D, hUset, continuationDomain, GeneralReference.continuation] using hJOne
  have hJLambda' : MemLp JLambda p.q (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa [U, D, hUset, continuationDomain, GeneralReference.continuation] using hJLambda
  have hWdata := source_height_w_tendsto p D d.bottom hD lambda
    JOne JLambda
    hJOne' hJLambda'
  letI : TopologicalSpace (HilbertVec n) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hW0 : MemLp W₀ p.q (volume.restrict U) := by
    exact (hJOne.const_smul lambda).sub hJLambda
  have hV₀ : MemLp V₀ p.q (volume.restrict U) := by
    exact hthetaTop.smul hW0
  have hVmem (τ : ℝ) (hτ : 0 < τ) : MemLp (Vτ τ) p.q
      (volume.restrict U) := by
    rw [hUset]
    change MemLp ((fun z : Space n × ℝ => θ z.2) •
      regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda) p.q
      (volume.restrict (D ×ˢ Ioi d.bottom))
    exact hthetaTop'.smul (hWdata.1 τ hτ)
  have hWlimit : Tendsto (fun τ : ℝ => eLpNorm
      (regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda - W₀) p.q
      (volume.restrict U)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [hUset]
    change Tendsto (fun τ : ℝ => eLpNorm
      (fun z => lambda • PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne z -
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda z - (lambda • JOne z - JLambda z))
      p.q (volume.restrict (D ×ˢ Ioi d.bottom))) (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact hWdata.2
  have hVlimit : Tendsto (fun τ : ℝ => eLpNorm (Vτ τ - V₀) p.q
      (volume.restrict U)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun τ : ℝ => eLpNorm
        (regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda - W₀) p.q
        (volume.restrict U)) (𝓝[>] (0 : ℝ)) (𝓝 0) := hWlimit
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      calc
        eLpNorm (Vτ τ - V₀) p.q (volume.restrict U) =
            eLpNorm (fun z => θ z.2 •
              (regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda z - W₀ z))
              p.q (volume.restrict U) := by
          apply eLpNorm_congr_ae
          filter_upwards [] with z
          simp [Vτ, V₀, smul_sub]
        _ ≤ eLpNorm (regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda - W₀)
            p.q (volume.restrict U) := by
          have hWmem : MemLp (regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda)
              p.q (volume.restrict U) := by
            rw [hUset]
            exact hWdata.1 τ hτ
          apply eLpNorm_mono_ae
            (hthetaTop.aestronglyMeasurable.smul (hWmem.sub hW0).aestronglyMeasurable)
          filter_upwards [] with z
          simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
          calc
            ‖θ z.2‖ * ‖regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda z - W₀ z‖ ≤
                1 * ‖regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda z - W₀ z‖ :=
              mul_le_mul_of_nonneg_right (by
                rw [Real.norm_eq_abs, abs_of_nonneg (hθbounds z.2).1]
                exact (hθbounds z.2).2) (norm_nonneg _)
            _ = _ := one_mul _
  have hFmem : MemLp F p.dual.q (volume.restrict U) := by
    have hFOne := Equation.Internal.memLp_pFlux p hJOne
    have hFLambda := Equation.Internal.memLp_pFlux p hJLambda
    exact (hFOne.const_smul (-lambda)).add hFLambda
  letI : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hFint : Integrable (fun z => inner ℝ (F z) (V₀ z))
      (volume.restrict U) := Analysis.Internal.integrable_dual_inner p hFmem hV₀
  have hVeventually : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), MemLp (Vτ τ) p.q
      (volume.restrict U) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hVmem τ hτ
  have hPairEventually : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      MemLp F p.dual.q (volume.restrict U) ∧ MemLp (Vτ τ) p.q
        (volume.restrict U) := by
    filter_upwards [hVeventually] with τ hτ
    exact ⟨hFmem, hτ⟩
  have hPairLimit :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
      p hFmem hV₀
      hPairEventually
      (by
        have hz : (fun z => F z - F z) = 0 := by funext z; simp
        rw [hz, eLpNorm_zero]
        exact tendsto_const_nhds)
      hVlimit
  have hXeq (τ : ℝ) : cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda =
      ∫ z, inner ℝ (F z) (Vτ τ z) ∂volume.restrict U := by
    dsimp [cutoffFluxPairing, F, Vτ, V₀, W₀, U, θ, continuationDomain]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [regularizedGradientDifference, inner_add_left, inner_smul_left,
      inner_smul_right]
  have hXlimit : Tendsto
      (fun τ : ℝ => cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, inner ℝ (F z) (V₀ z) ∂volume.restrict U)) := by
    apply hPairLimit.congr'
    exact Eventually.of_forall fun τ => (hXeq τ).symm
  have hSle (τ : ℝ) (hτ : 0 < τ) :
      sourcePairing hn p hp d lambda τ hlambda.1 ≤
        cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda +
          collarErrorIntegral D a c θ q
            (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) := by
    have hSlab := source_height_cross_energy_slab_pairing hn p hp d lambda τ a c
      hlambda hτ hba hac lo hi s T hInterior hst hK hKQ θ hθ hθc hθsupp
      (fun t => (hθbounds t).1) (fun t => (hθbounds t).2) hθK
      JOne JLambda hCohOne hCohLambda hJOne hJLambda
    have hDiss' : crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ ≤
        collarErrorIntegral D a c θ q
          (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) := by
      simpa [crossEnergySlabDissipationIntegral, crossEnergySlab, potentialDifference,
        crossEnergySlabDissipationWeight, regularizedDifference, crossEnergyCutoffDissipationIntegral,
        crossEnergyCutoffDissipationWeight,
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage,
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage,
        q, θ, D] using hDiss τ hτ
    rw [hSlab]
    linarith [hDiss']
  have hSum : Tendsto (fun τ : ℝ =>
      cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda +
        collarErrorIntegral D a c θ q
          (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, inner ℝ (F z) (V₀ z) ∂volume.restrict U)) := by
    simpa using hXlimit.add hRlim
  apply le_of_tendsto_of_tendsto hS0 hSum
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact hSle τ hτ

/-- Remove the literal
terminal cutoff after first taking the regularization limit on each finite
slab. -/
private theorem source_height_flux_nonneg {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)))
    (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hCohOne : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d) (unitHeightPotential p d) JOne)
    (hCohLambda : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d)
      (lowerHeightPotential p d lambda hlambda.1) JLambda)
    (hJOne : MemLp JOne p.q (volume.restrict (continuationDomain d)))
    (hJLambda : MemLp JLambda p.q (volume.restrict (continuationDomain d)))
    (hS0 : Tendsto (fun τ : ℝ => sourcePairing hn p hp d lambda τ hlambda.1)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    0 ≤ ∫ z in continuationDomain d,
      inner ℝ
        ((-lambda) • Equation.pFlux p (JOne z) + Equation.pFlux p (JLambda z))
        (lambda • JOne z - JLambda z) := by
  classical
  let D : Set (Space n) := d.domain.carrier
  let U : Set (Space n × ℝ) := continuationDomain d
  let F : Space n × ℝ → HilbertVec n := fun z =>
    (-lambda) • Equation.pFlux p (JOne z) + Equation.pFlux p (JLambda z)
  let W₀ : Space n × ℝ → HilbertVec n := fun z => lambda • JOne z - JLambda z
  let g₀ : Space n × ℝ → ℝ := fun z => inner ℝ (F z) (W₀ z)
  have hD : MeasurableSet D := d.domain.geometry.1.measurableSet
  have hUmeas : MeasurableSet U := by
    simpa [U, continuationDomain, GeneralReference.continuation] using
      hD.prod measurableSet_Ioi
  have hKsubset : d.compactSet ⊆ D ×ˢ Ioi d.bottom := by
    intro z hz
    rcases d.subset hz with ⟨hx, hbt, _⟩
    exact ⟨hx, hbt⟩
  obtain ⟨⟨mgeo, hgeometry⟩, hpoint⟩ :=
    symmetric_terminal_cutoff_geometry D d.bottom d.compactSet
      d.isCompact hKsubset
  obtain ⟨_, _, hstrip⟩ :=
    source_height_q_data hn p hp d lambda hlambda
  obtain ⟨η₀, hη₀, _hqzero⟩ := hstrip
  have hlocalize :=
    source_height_cutoff_lower_ramp_localization d.bottom η₀ hη₀
  obtain ⟨B, hB, hBbound⟩ :=
    source_height_cutoff_negative_derivative_bound d.bottom
  have hgeometryEvent : ∀ᶠ m : ℕ in atTop,
      crossEnergyCutoffPairingSlab D d.bottom m ⊆ D ×ˢ Ioi d.bottom ∧
      d.compactSet ⊆ crossEnergyCutoffPairingSlab D d.bottom m ∧
      HasCompactSupport (timeCutoff d.bottom m) ∧
      ContDiff ℝ (⊤ : ℕ∞) (timeCutoff d.bottom m) ∧
      tsupport (timeCutoff d.bottom m) ⊆
        Ioo (d.bottom + cutoffWidth m / 2)
          (upperRampStart d.bottom m + 2) ∧
      (∀ t, 0 ≤ timeCutoff d.bottom m t ∧
        timeCutoff d.bottom m t ≤ 1) ∧
      (∀ t ∈ Prod.snd '' d.compactSet,
        timeCutoff d.bottom m t = 1) := by
    filter_upwards [Filter.eventually_atTop.2 ⟨mgeo, fun m hm => hgeometry m hm⟩]
      with m hm
    exact hm
  have hnonnegEvent : ∀ᶠ m : ℕ in atTop,
      0 ≤ ∫ z in U, inner ℝ (F z)
        ((timeCutoff d.bottom m z.2) • W₀ z) := by
    filter_upwards [hgeometryEvent, hlocalize, hBbound] with m hgeo hloc hweight
    rcases hgeo with ⟨hQsub, hKQ, hθc, hθcont, hθsupp, hθrange, hθplateau⟩
    let a : ℝ := d.bottom + cutoffWidth m / 2
    let c : ℝ := upperRampStart d.bottom m + 2
    have hba : d.bottom < a := by
      have hden : 0 < (m : ℝ) + 2 := by positivity
      have hδ : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.mpr hden
      dsimp [a, cutoffWidth]
      linarith
    have hac : a < c := by
      dsimp [a, c, cutoffWidth,
        upperRampStart]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hden : 2 ≤ (m : ℝ) + 2 := by linarith
      have hfrac : 1 / ((m : ℝ) + 2) < 1 := by
        apply (div_lt_one (by linarith)).2
        linarith
      have hfrac' : (1 / ((m : ℝ) + 2)) / 2 < 1 := by linarith
      linarith
    have hcut :
        crossEnergyCutoffPairingSlab D d.bottom m ⊆ U ∧
        d.compactSet ⊆ crossEnergyCutoffPairingSlab D d.bottom m ∧
        HasCompactSupport (timeCutoff d.bottom m) ∧
        ContDiff ℝ (⊤ : ℕ∞) (timeCutoff d.bottom m) ∧
        tsupport (timeCutoff d.bottom m) ⊆ Ioo a c ∧
        (∀ t, 0 ≤ timeCutoff d.bottom m t ∧
          timeCutoff d.bottom m t ≤ 1) ∧
        (∀ t ∈ Prod.snd '' d.compactSet,
          timeCutoff d.bottom m t = 1) := by
      refine ⟨?_, hKQ, hθc, hθcont, ?_, hθrange, hθplateau⟩
      · simpa [U, D, continuationDomain, GeneralReference.continuation] using hQsub
      · simpa [a, c] using hθsupp
    have hweight' : ∀ t,
        negativeTimeCutoffDerivative d.bottom m t ≤ B :=
      fun t => (hweight t).2.1
    have hfixed := source_height_fixed_cutoff_nonneg
      hn p hp d lambda hlambda lo hi s T hInterior hst hK m a c hba hac hcut
      η₀ _hqzero hloc B hweight' JOne JLambda hCohOne hCohLambda
      hJOne hJLambda hS0
    simpa [U, F, W₀] using hfixed
  have hFmem : MemLp F p.dual.q (volume.restrict U) := by
    exact (Equation.Internal.memLp_pFlux p hJOne).const_smul (-lambda) |>.add
      (Equation.Internal.memLp_pFlux p hJLambda)
  letI : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hWmem : MemLp W₀ p.q (volume.restrict U) := by
    exact (hJOne.const_smul lambda).sub hJLambda
  have hIntegrable : Integrable g₀ (volume.restrict U) := by
    exact Analysis.Internal.integrable_dual_inner p hFmem hWmem
  let g : ℕ → Space n × ℝ → ℝ := fun m z =>
    timeCutoff d.bottom m z.2 * g₀ z
  have hmeas : ∀ᶠ m : ℕ in atTop,
      AEStronglyMeasurable (g m) (volume.restrict U) := by
    filter_upwards [hgeometryEvent] with m hgeo
    exact (hgeo.2.2.2.1.continuous.comp continuous_snd).aestronglyMeasurable.mul
      hIntegrable.aestronglyMeasurable
  have hdom : ∀ᶠ m : ℕ in atTop, ∀ᵐ z ∂(volume.restrict U),
      ‖g m z‖ ≤ ‖g₀ z‖ := by
    filter_upwards [hgeometryEvent] with m hgeo
    filter_upwards [] with z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |timeCutoff d.bottom m z.2| * |g₀ z| ≤ 1 * |g₀ z| :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hgeo.2.2.2.2.2.1 z.2).1],
          (hgeo.2.2.2.2.2.1 z.2).2⟩) (abs_nonneg _)
      _ = |g₀ z| := one_mul _
  have hpointwise : ∀ᵐ z ∂(volume.restrict U),
      Tendsto (fun m : ℕ => g m z) atTop (𝓝 (g₀ z)) := by
    filter_upwards [ae_restrict_mem hUmeas] with z hz
    have ht : d.bottom < z.2 := hz.2
    have hevent := hpoint z.2 ht
    have heq : ∀ᶠ m : ℕ in atTop, g₀ z = g m z := by
      filter_upwards [hevent] with m hm
      have hm' : timeCutoff d.bottom m z.2 = 1 := by
        change (fun m t => Real.smoothTransition
          ((t - d.bottom) / (1 / ((m : ℝ) + 2)) - 1) *
          Real.smoothTransition (d.bottom + (m : ℝ) + 1 - t)) m z.2 = 1 at hm
        simpa [timeCutoff, cutoffWidth,
          upperRampStart] using hm
      simp [g, hm']
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => g₀ z) atTop (𝓝 (g₀ z))).congr' heq
  have hlimit : Tendsto (fun m : ℕ => ∫ z in U, g m z) atTop
      (𝓝 (∫ z in U, g₀ z)) :=
    tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict U)
      (l := atTop) (F := g) (f := g₀) (bound := fun z => ‖g₀ z‖)
      hmeas hdom hIntegrable.norm hpointwise
  have hnonneg' : ∀ᶠ m : ℕ in atTop, 0 ≤ ∫ z in U, g m z := by
    filter_upwards [hnonnegEvent] with m hm
    have heq : (∫ z in U, inner ℝ (F z)
        ((timeCutoff d.bottom m z.2) • W₀ z)) =
        ∫ z in U, g m z := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [g, g₀, inner_smul_right]
    rw [← heq]
    exact hm
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit hnonneg'

/-- The nonnegative
limiting signed flux yields the cross-energy estimate. -/
private theorem source_height_energy_cross_bound {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)))
    (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hCohOne : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d) (unitHeightPotential p d) JOne)
    (hCohLambda : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d)
      (lowerHeightPotential p d lambda hlambda.1) JLambda)
    (hJOne : MemLp JOne p.q (volume.restrict (continuationDomain d)))
    (hJLambda : MemLp JLambda p.q (volume.restrict (continuationDomain d)))
    (hS0 : Tendsto (fun τ : ℝ => sourcePairing hn p hp d lambda τ hlambda.1)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∫ z in continuationDomain d, ‖JLambda z‖ ^ p.val) +
      lambda ^ 2 * (∫ z in continuationDomain d, ‖JOne z‖ ^ p.val) ≤
      lambda * ((∫ z in continuationDomain d,
        inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)) +
        (∫ z in continuationDomain d,
          inner ℝ (Equation.pFlux p (JLambda z)) (JOne z))) := by
  classical
  let U := continuationDomain d
  let EOne : ℝ := ∫ z in U, ‖JOne z‖ ^ p.val
  let ELambda : ℝ := ∫ z in U, ‖JLambda z‖ ^ p.val
  let FOneLambda : ℝ := ∫ z in U,
    inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)
  let FLambdaOne : ℝ := ∫ z in U,
    inner ℝ (Equation.pFlux p (JLambda z)) (JOne z)
  let F : Space n × ℝ → HilbertVec n := fun z =>
    (-lambda) • Equation.pFlux p (JOne z) + Equation.pFlux p (JLambda z)
  let W₀ : Space n × ℝ → HilbertVec n := fun z => lambda • JOne z - JLambda z
  have hflux := source_height_flux_nonneg hn p hp d lambda hlambda
    lo hi s T hInterior hst hK JOne JLambda hCohOne hCohLambda hJOne hJLambda hS0
  letI : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have h11 : Integrable (fun z => inner ℝ (Equation.pFlux p (JOne z)) (JOne z))
      (volume.restrict U) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hJOne) hJOne
  have h12 : Integrable (fun z => inner ℝ (Equation.pFlux p (JOne z)) (JLambda z))
      (volume.restrict U) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hJOne) hJLambda
  have h21 : Integrable (fun z => inner ℝ (Equation.pFlux p (JLambda z)) (JOne z))
      (volume.restrict U) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hJLambda) hJOne
  have h22 : Integrable (fun z => inner ℝ (Equation.pFlux p (JLambda z)) (JLambda z))
      (volume.restrict U) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hJLambda) hJLambda
  have h11eq : (∫ z in U, inner ℝ (Equation.pFlux p (JOne z)) (JOne z)) = EOne := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [real_inner_comm, Equation.Internal.inner_self_pFlux]
  have h22eq : (∫ z in U, inner ℝ (Equation.pFlux p (JLambda z)) (JLambda z)) = ELambda := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [real_inner_comm, Equation.Internal.inner_self_pFlux]
  have h12eq : (∫ z in U,
      inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)) = FOneLambda := rfl
  have h21eq : (∫ z in U,
      inner ℝ (Equation.pFlux p (JLambda z)) (JOne z)) = FLambdaOne := rfl
  let A : Space n × ℝ → ℝ := fun z =>
    -lambda ^ 2 * inner ℝ (Equation.pFlux p (JOne z)) (JOne z)
  let B : Space n × ℝ → ℝ := fun z =>
    lambda * inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)
  let C : Space n × ℝ → ℝ := fun z =>
    lambda * inner ℝ (Equation.pFlux p (JLambda z)) (JOne z)
  let G : Space n × ℝ → ℝ := fun z =>
    inner ℝ (Equation.pFlux p (JLambda z)) (JLambda z)
  have hA : Integrable A (volume.restrict U) := h11.const_mul (-(lambda ^ 2))
  have hB : Integrable B (volume.restrict U) := h12.const_mul lambda
  have hC : Integrable C (volume.restrict U) := h21.const_mul lambda
  have hAB : Integrable (fun z => A z + B z) (volume.restrict U) := hA.add hB
  have hABC : Integrable (fun z => A z + B z + C z) (volume.restrict U) := hAB.add hC
  have hG : Integrable G (volume.restrict U) := h22
  have henergyIdentity :
      (∫ z in U, inner ℝ (F z) (W₀ z)) =
        -lambda ^ 2 * EOne + lambda * FOneLambda +
          lambda * FLambdaOne - ELambda := by
    calc
      (∫ z in U, inner ℝ (F z) (W₀ z)) =
          ∫ z in U, (A z + B z + C z - G z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [F, W₀, inner_add_left, inner_sub_right, inner_smul_left,
          inner_smul_right]
        have hs1 : inner ℝ (Equation.pFlux p (JOne z)) (JOne z) =
            ‖JOne z‖ ^ p.val := by
          rw [real_inner_comm, Equation.Internal.inner_self_pFlux]
        have hs2 : inner ℝ (Equation.pFlux p (JLambda z)) (JLambda z) =
            ‖JLambda z‖ ^ p.val := by
          rw [real_inner_comm, Equation.Internal.inner_self_pFlux]
        simp [A, B, C, G, hs1, hs2]
        ring
      _ = -lambda ^ 2 * EOne + lambda * FOneLambda +
            lambda * FLambdaOne - ELambda := by
        rw [integral_sub hABC hG, integral_add hAB hC, integral_add hA hB,
          integral_const_mul, integral_const_mul, integral_const_mul,
          h11eq, h12eq, h21eq, h22eq]
  have hflux' : 0 ≤ -lambda ^ 2 * EOne + lambda * FOneLambda +
      lambda * FLambdaOne - ELambda := by
    rw [← henergyIdentity]
    simpa [U, F, W₀] using hflux
  change ELambda + lambda ^ 2 * EOne ≤ lambda * (FOneLambda + FLambdaOne)
  linarith only [hflux']

private theorem source_height_measure_eq_canonical {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (J : Space n × ℝ → HilbertVec n)
    (hμ : IsLocallyFiniteMeasure μ) (hreg : Measure.Regular μ)
    (hCoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom)
      (GeneralReference.compactBalayageToReal p d) J)
    (hRep : ∀ φ : Analysis.smoothTestSubmodule
        (GeneralReference.continuation d.domain d.bottom),
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p
        (GeneralReference.compactBalayageToReal p d) J φ.val)
        (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
      (∫ z in GeneralReference.continuation d.domain d.bottom,
        Equation.LocalEnergy.Weak.weakIntegrand p
          (GeneralReference.compactBalayageToReal p d) J φ.val z) =
        ∫ z : GeneralReference.continuation d.domain d.bottom,
          φ.val z.val ∂μ) :
    μ = GeneralReference.continuationMeasure hn p (Or.inr hp) d := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hPotential : GeneralReference.IsPotentialRieszMeasure p U
      (fun z : U => GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z) μ := by
    refine ⟨hU, GeneralReference.compactBalayageToReal p d, ?_, ?_⟩
    · intro z
      have hz : z.val ∈ GeneralReference.continuation d.domain d.bottom := by
        exact z.property
      simp only [GeneralReference.compactBalayageToReal, dif_pos hz]
      have ⟨u, hu, _hsuper, _hweak, hnonneg, hbound, _hzero,
          _hstrip, _hoff⟩ :=
        PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
          d.domain d.bottom (GeneralReference.compactObstacle d)
      have hObstacle (w : Space n × ℝ) :
          (GeneralReference.compactObstacle d).function w ≤ d.height := by
        by_cases hw : w ∈ d.compactSet <;>
          simp [GeneralReference.compactObstacle, hw, d.height_pos.le]
      have hupper : GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≠ ⊤ := by
        apply ne_top_of_le_ne_top (EReal.coe_ne_top d.height)
        rw [← hu z]
        exact_mod_cast hbound d.height hObstacle z z.property
      have hlower : GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≠ ⊥ := by
        apply ne_of_gt
        rw [← hu z]
        exact (EReal.bot_lt_coe 0).trans_le (by exact_mod_cast hnonneg z z.property)
      exact EReal.coe_toReal hupper hlower
    · exact ⟨hμ, hreg, J, hCoh, hRep⟩
  exact (GeneralReference.continuationMeasure_characterization hn p (Or.inr hp)
    d μ).mp hPotential

/-- Choose one
Young constant before the datum and retain the literal canonical Riesz
measures and their shared coherent gradients while proving the absorbed
energy estimate needed by the box-mass consumer. -/
theorem source_height_absorbed_energy {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C_Y : ℝ, 0 ≤ C_Y ∧ ∀ {N : ℕ}
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (_hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (_hst : ∀ j, s j < T j)
    (_hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j))) ,
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let U := GeneralReference.continuation d.domain d.bottom
    let C : Fin N → Set (Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
    let POne := GeneralReference.compactBalayageToReal p dOne
    let PLambda := GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) →
      POne z = 1 ∧ PLambda z = lambda ∧ q z = 0) ∧
    let μOne : Measure U :=
      GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
    let μLambda : Measure U :=
      GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
    ∃ (JOne JLambda : Space n × ℝ → HilbertVec n),
      IsLocallyFiniteMeasure μOne ∧ Measure.Regular μOne ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) =
          ∫ z : U, φ.val z.val ∂μOne) ∧
      IsLocallyFiniteMeasure μLambda ∧ Measure.Regular μLambda ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) =
          ∫ z : U, φ.val z.val ∂μLambda) ∧
      MemLp JOne p.q (volume.restrict U) ∧
      MemLp JLambda p.q (volume.restrict U) ∧
      |∫ z in U, inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)| ≤
        (∫ z in U, ‖JOne z‖^p.val)^((p.val-1)/p.val) *
          (∫ z in U, ‖JLambda z‖^p.val)^(1/p.val) ∧
      |∫ z in U, inner ℝ (Equation.pFlux p (JLambda z)) (JOne z)| ≤
        (∫ z in U, ‖JLambda z‖^p.val)^((p.val-1)/p.val) *
          (∫ z in U, ‖JOne z‖^p.val)^(1/p.val) ∧
      (∀ j, μOne (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 ∧
        μLambda (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      0 ≤ (∫ z in U, ‖JOne z‖^p.val) ∧
      0 ≤ (∫ z in U, ‖JLambda z‖^p.val) ∧
      Tendsto (fun τ : ℝ =>
        (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μOne) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda)
        (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ τ : ℝ, 0 < τ →
        let W : Space n × ℝ → HilbertVec n := fun z =>
          lambda • (∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)) -
          ∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)
        MemLp W p.q (volume.restrict U) ∧
        Integrable (fun z => inner ℝ (Equation.pFlux p (JOne z)) (W z))
          (volume.restrict U) ∧
        Integrable (fun z => inner ℝ (Equation.pFlux p (JLambda z)) (W z))
          (volume.restrict U)) ∧
      (∫ z in U, ‖JLambda z‖^p.val) ≤
        C_Y * (lambda ^ p.val + lambda ^ (p.val / (p.val - 1))) *
          (∫ z in U, ‖JOne z‖^p.val) := by
  classical
  obtain ⟨C_Y, hCY, hYoung⟩ :=
    PParabolic.Capacity.Internal.Necessity.height_cross_energy_source_young_absorption p
  refine ⟨C_Y, hCY, ?_⟩
  intro N d lambda hlambda lo hi s T hInterior hst hK
  dsimp only
  obtain ⟨hcontact, μOne, μLambda, JOne, JLambda,
      hμOne, hregOne, hCohOne, hRieszOne,
      hμLambda, hregLambda, hCohLambda, hRieszLambda,
      hJOne, hJLambda, hHolderOne, hHolderLambda, hTop,
      hEOne, hELambda, hS0, hW⟩ :=
    source_height_cross_energy_fixed_data hn p hp d lambda hlambda
      lo hi s T hInterior hst hK
  have hμOneEq : μOne = unitHeightMeasure hn p hp d := by
    have h := source_height_measure_eq_canonical hn p hp
      (unitHeightDatum d) μOne JOne hμOne hregOne hCohOne hRieszOne
    simpa [unitHeightMeasure, unitHeightDatum] using h
  have hμLambdaEq : μLambda = lowerHeightMeasure hn p hp d lambda hlambda.1 := by
    have h := source_height_measure_eq_canonical hn p hp
      (lowerHeightDatum d lambda hlambda.1) μLambda JLambda hμLambda hregLambda
      hCohLambda hRieszLambda
    simpa [lowerHeightMeasure, lowerHeightDatum] using h
  have hS0' : Tendsto (fun τ : ℝ => sourcePairing hn p hp d lambda τ hlambda.1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hS0.congr'
    filter_upwards [] with τ
    simp only [sourcePairing]
    rw [← hμOneEq, ← hμLambdaEq]
    simp [regularizedDifference, potentialDifference,
      unitHeightPotential, lowerHeightPotential,
      continuationDomain, unitHeightDatum, lowerHeightDatum,
      PParabolic.GeneralReference.compactBalayageToReal,
      slab_average_scalar_rewrite]
  subst μOne
  subst μLambda
  refine ⟨hcontact, JOne, JLambda,
    hμOne, hregOne, hCohOne, hRieszOne,
    hμLambda, hregLambda, hCohLambda, hRieszLambda,
    hJOne, hJLambda, hHolderOne, hHolderLambda, hTop,
    hEOne, hELambda, hS0, hW, ?_⟩
  have hcross := source_height_energy_cross_bound hn p hp d lambda hlambda
    lo hi s T hInterior hst hK JOne JLambda hCohOne hCohLambda hJOne hJLambda
    hS0'
  let EOne : ℝ := ∫ z in GeneralReference.continuation d.domain d.bottom,
    ‖JOne z‖ ^ p.val
  let ELambda : ℝ := ∫ z in GeneralReference.continuation d.domain d.bottom,
    ‖JLambda z‖ ^ p.val
  let FOneLambda : ℝ := ∫ z in GeneralReference.continuation d.domain d.bottom,
    inner ℝ (Equation.pFlux p (JOne z)) (JLambda z)
  let FLambdaOne : ℝ := ∫ z in GeneralReference.continuation d.domain d.bottom,
    inner ℝ (Equation.pFlux p (JLambda z)) (JOne z)
  have hholder : FOneLambda + FLambdaOne ≤
      EOne ^ ((p.val - 1) / p.val) * ELambda ^ (1 / p.val) +
        ELambda ^ ((p.val - 1) / p.val) * EOne ^ (1 / p.val) := by
    calc
      FOneLambda + FLambdaOne ≤ |FOneLambda| + |FLambdaOne| :=
        add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ EOne ^ ((p.val - 1) / p.val) * ELambda ^ (1 / p.val) +
            ELambda ^ ((p.val - 1) / p.val) * EOne ^ (1 / p.val) :=
        add_le_add (by simpa [FOneLambda, EOne, ELambda] using hHolderOne)
          (by simpa [FLambdaOne, EOne, ELambda] using hHolderLambda)
  have hcrossYoung : ELambda + lambda ^ 2 * EOne ≤
      lambda * (EOne ^ ((p.val - 1) / p.val) * ELambda ^ (1 / p.val) +
        ELambda ^ ((p.val - 1) / p.val) * EOne ^ (1 / p.val)) := by
    calc
      ELambda + lambda ^ 2 * EOne ≤ lambda * (FOneLambda + FLambdaOne) := by
        simpa [EOne, ELambda, FOneLambda, FLambdaOne] using hcross
      _ ≤ lambda * (EOne ^ ((p.val - 1) / p.val) * ELambda ^ (1 / p.val) +
          ELambda ^ ((p.val - 1) / p.val) * EOne ^ (1 / p.val)) :=
        mul_le_mul_of_nonneg_left hholder hlambda.1.le
  have hbound := hYoung lambda EOne ELambda hlambda.1.le hEOne hELambda hcrossYoung
  simpa [EOne, ELambda] using hbound

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
