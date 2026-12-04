/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.FunctionSpaces.TimeDependent.ForwardExponential
import PParabolic.FunctionSpaces.TimeDependent.ProbabilityAverages

import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.ZeroTraceForwardAverage

/-! Fixed finite-box, two-height forward-gradient data for the parabolic capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem forward_kernel_memLp (p : Exponent) {τ : ℝ}
    (hτ : 0 < τ) (t : ℝ) :
    MemLp (fun s : ℝ => τ⁻¹ * Real.exp ((t-s)/τ)) p.q
      (volume.restrict (Ioi t)) := by
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  have hkcont : Continuous k := by
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_id |>.div_const τ))
  have hint : Integrable k (volume.restrict (Ioi t)) := by
    have hi := (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ t)
      |>.const_mul (τ⁻¹ * Real.exp (t/τ))
    apply hi.congr
    filter_upwards with s
    dsimp only [k]
    rw [show (t-s)/τ = t/τ + -s/τ by ring, Real.exp_add]
    ring
  have hbound : ∀ᵐ s ∂volume.restrict (Ioi t), ‖k s‖ ≤ τ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change t < s at hs
    have he : Real.exp ((t-s)/τ) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
    simp only [k, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hτ) (Real.exp_pos _))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_pos.mpr hτ).le
  apply (integrable_norm_rpow_iff hkcont.aestronglyMeasurable
    p.q_ne_zero p.q_lt_top.ne).mp
  rw [p.q_toReal]
  exact PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le
    p.one_lt.le hint.norm hbound

/-- The literal difference of the two fixed-height general-reference balayages has
one global zero-trace Bochner profile, and the profile's second coordinate is
its actual weak spatial gradient on almost every time slice. -/
theorem actual_q_global_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    ∃ uOne uLambda : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation dOne.domain dOne.bottom,
        (uOne z.val : EReal) = GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) z) ∧
      (∀ z : GeneralReference.continuation dLambda.domain dLambda.bottom,
        (uLambda z.val : EReal) = GeneralReference.balayage p dLambda.domain dLambda.bottom
          (GeneralReference.compactObstacle dLambda) z) ∧
    ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
      MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => lambda * uOne (x,t) - uLambda (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        FunctionSpaces.HasWeakGradientOn d.domain.carrier
          (fun x => lambda * uOne (x,t) - uLambda (x,t))
          (fun x i => (w t).val.snd x i)) ∧
      (∀ᵐ x ∂volume.restrict d.domain.carrier,
        ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          HasDerivAt
            (fun t => τ⁻¹ * ∫ s in Ioi t,
              (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ))
            ((τ⁻¹ * (∫ s in Ioi t,
              (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ)) -
                (lambda * uOne (x,t) - uLambda (x,t))) / τ) t) ∧
      (∀ t, d.bottom < t →
        ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
          W = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s
            ∂volume.restrict (Ioi t) ∧
          W.val.fst = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.fst
            ∂volume.restrict (Ioi t) ∧
          W.val.snd = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.snd
            ∂volume.restrict (Ioi t) ∧
          FunctionSpaces.HasWeakGradientOn d.domain.carrier
            (W.val.fst : Space n → ℝ) (fun x i => W.val.snd x i)) := by
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  obtain ⟨uOne, huOne, _hsOne, _hwOne, hnonnegOne, hboundOne,
      hzeroOne, _hstripOne, _hoffOne⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dOne.domain dOne.bottom (GeneralReference.compactObstacle dOne)
  obtain ⟨uLambda, huLambda, _hsLambda, _hwLambda, hnonnegLambda,
      hboundLambda, hzeroLambda, _hstripLambda, _hoffLambda⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dLambda.domain dLambda.bottom (GeneralReference.compactObstacle dLambda)
  rcases hzeroOne with ⟨hmeasOne, ⟨wOne, hwOne, hvalOne⟩, _hinitOne⟩
  rcases hzeroLambda with ⟨hmeasLambda, ⟨wLambda, hwLambda, hvalLambda⟩,
    _hinitLambda⟩
  let q : Space n × ℝ → ℝ := fun z => lambda * uOne z - uLambda z
  let w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
    fun t => lambda • wOne t - wLambda t
  have hw : MemLp w p.q (volume.restrict (Ioi d.bottom)) :=
    (hwOne.const_smul lambda).sub hwLambda
  have hval : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
        fun x => q (x,t) := by
    filter_upwards [hvalOne, hvalLambda] with t hOne hLambda
    filter_upwards [Lp.coeFn_sub (lambda • (wOne t).val.fst) (wLambda t).val.fst,
      Lp.coeFn_smul lambda (wOne t).val.fst, hOne, hLambda]
      with x hsub hsm hOneX hLambdaX
    change (lambda • (wOne t).val.fst - (wLambda t).val.fst) x = q (x,t)
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hOneX, hLambdaX]
    simp only [q, smul_eq_mul]
  have hgrad : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      FunctionSpaces.HasWeakGradientOn d.domain.carrier
        (fun x => q (x,t)) (fun x i => (w t).val.snd x i) := by
    filter_upwards [hval] with t ht
    have hSob : FunctionSpaces.Internal.IsSobolevPair p d.domain.carrier (w t).val :=
      (FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p d.domain.geometry.1)
        (w t).property
    change FunctionSpaces.HasWeakGradientOn d.domain.carrier
      ((w t).val.fst : Space n → ℝ)
      (fun x i => (w t).val.snd x i) at hSob
    exact (FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hSob)
      ht (fun _ => EventuallyEq.rfl))
  have hψOne : ∀ z, (GeneralReference.compactObstacle dOne).function z ≤ 1 := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dOne, hz]
  have hψLambda : ∀ z, (GeneralReference.compactObstacle dLambda).function z ≤ lambda := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dLambda, hz, hlambda.1.le]
  have huOneBound : ∀ z ∈ GeneralReference.continuation dOne.domain dOne.bottom,
      0 ≤ uOne z ∧ uOne z ≤ 1 := by
    intro z hz
    exact ⟨hnonnegOne z hz, hboundOne 1 hψOne z hz⟩
  have huLambdaBound : ∀ z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom,
      0 ≤ uLambda z ∧ uLambda z ≤ lambda := by
    intro z hz
    exact ⟨hnonnegLambda z hz, hboundLambda lambda hψLambda z hz⟩
  have hqBound : ∀ z ∈ GeneralReference.continuation d.domain d.bottom, |q z| ≤ lambda := by
    intro z hz
    have hz1 : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa only [dOne] using hz
    have hzL : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa only [dLambda] using hz
    have h1 := huOneBound z hz1
    have hL := huLambdaBound z hzL
    have hprod0 : 0 ≤ lambda * uOne z := mul_nonneg hlambda.1.le h1.1
    have hprod1 : lambda * uOne z ≤ lambda := by
      nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr h1.2)]
    dsimp only [q]
    apply abs_le.mpr
    constructor <;> nlinarith [hprod0, hprod1, hL.1, hL.2]
  have hmeasure :
      (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict (GeneralReference.continuation d.domain d.bottom) := by
    change (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
      volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hqmeas : AEStronglyMeasurable q
      ((volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom))) := by
    rw [hmeasure]
    exact (hmeasOne.const_mul lambda).sub hmeasLambda
  have hderiv : ∀ᵐ x ∂volume.restrict d.domain.carrier,
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt
          (fun t => τ⁻¹ * ∫ s in Ioi t,
            (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ))
          ((τ⁻¹ * (∫ s in Ioi t,
            (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ)) -
              (lambda * uOne (x,t) - uLambda (x,t))) / τ) t := by
    filter_upwards [hqmeas.prodMk_left,
      ae_restrict_mem d.domain.geometry.1.measurableSet] with x hxm hx
    have hqb : ∀ s ∈ Ioi d.bottom, |q (x,s)| ≤ lambda := by
      intro s hs
      exact hqBound (x,s) ⟨hx, hs⟩
    have hiq := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded
      hτ hxm hqb
    simpa only [q] using
      PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt hτ hiq
  have havgProfile : ∀ t, d.bottom < t →
      ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
        W = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s
          ∂volume.restrict (Ioi t) ∧
        W.val.fst = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.fst
          ∂volume.restrict (Ioi t) ∧
        W.val.snd = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.snd
          ∂volume.restrict (Ioi t) ∧
        FunctionSpaces.HasWeakGradientOn d.domain.carrier
          (W.val.fst : Space n → ℝ) (fun x i => W.val.snd x i) := by
    intro t ht
    let ν := volume.restrict (Ioi t)
    let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
    have hsub : Ioi t ⊆ Ioi d.bottom := fun _ hs => ht.trans hs
    have hwT : MemLp w p.q ν :=
      hw.mono_measure (Measure.restrict_mono_set volume hsub)
    have hk : MemLp k p.dual.q ν :=
      forward_kernel_memLp p.dual hτ t
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hkw : MemLp (fun s => k s • w s) 1 ν := hwT.smul hk
    have hki : Integrable (fun s => k s • w s) ν := memLp_one_iff_integrable.mp hkw
    let W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
      ∫ s, k s • w s ∂ν
    have hW : W = ∫ s, k s • w s ∂ν := rfl
    let Lval : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 →L[ℝ]
        Lp ℝ p.q (volume.restrict d.domain.carrier) :=
      (WithLp.fstL p.q ℝ _ _).comp
        (FunctionSpaces.zeroTraceGraph p d.domain.geometry.1).subtypeL
    let Lgrad : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 →L[ℝ]
        Lp (HilbertVec n) p.q (volume.restrict d.domain.carrier) :=
      (WithLp.sndL p.q ℝ _ _).comp
        (FunctionSpaces.zeroTraceGraph p d.domain.geometry.1).subtypeL
    have hvalMap (Z : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1) :
        Lval Z = Z.val.fst := rfl
    have hgradMap (Z : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1) :
        Lgrad Z = Z.val.snd := rfl
    have hvalAvg : Lval W = ∫ s, k s • (w s).val.fst ∂ν := by
      calc
        Lval W = Lval (∫ s, k s • w s ∂ν) := by rw [hW]
        _ = ∫ s, Lval (k s • w s) ∂ν :=
          (Lval.integral_comp_comm hki).symm
        _ = ∫ s, k s • (w s).val.fst ∂ν := by
          apply integral_congr_ae
          filter_upwards with s
          rw [map_smul, hvalMap]
    have hgradAvg : Lgrad W = ∫ s, k s • (w s).val.snd ∂ν := by
      calc
        Lgrad W = Lgrad (∫ s, k s • w s ∂ν) := by rw [hW]
        _ = ∫ s, Lgrad (k s • w s) ∂ν :=
          (Lgrad.integral_comp_comm hki).symm
        _ = ∫ s, k s • (w s).val.snd ∂ν := by
          apply integral_congr_ae
          filter_upwards with s
          rw [map_smul, hgradMap]
    have hSob : FunctionSpaces.Internal.IsSobolevPair p d.domain.carrier W.val :=
      (FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p d.domain.geometry.1)
        W.property
    change FunctionSpaces.HasWeakGradientOn d.domain.carrier
      (W.val.fst : Space n → ℝ) (fun x i => W.val.snd x i) at hSob
    refine ⟨W, ?_, ?_, ?_, hSob⟩
    · exact hW
    · simpa only [Lval, hvalMap, hvalAvg, k, ν] using hvalAvg
    · simpa only [Lgrad, hgradMap, hgradAvg, k, ν] using hgradAvg
  exact ⟨uOne, uLambda, huOne, huLambda, w, hw, hval, hgrad, hderiv, havgProfile⟩

/-- The actual height-difference profile has one jointly measurable physical
gradient, its literal forward average is the weak gradient of the literal
averaged value, and its zero-trace profile averages converge strongly on
compact time slabs. -/
theorem forward_average_gradient {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    ∃ uOne uLambda : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation dOne.domain dOne.bottom,
        (uOne z.val : EReal) = GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) z) ∧
      (∀ z : GeneralReference.continuation dLambda.domain dLambda.bottom,
        (uLambda z.val : EReal) = GeneralReference.balayage p dLambda.domain dLambda.bottom
          (GeneralReference.compactObstacle dLambda) z) ∧
    ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
      MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => lambda * uOne (x,t) - uLambda (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        FunctionSpaces.HasWeakGradientOn d.domain.carrier
          (fun x => lambda * uOne (x,t) - uLambda (x,t))
          (fun x i => (w t).val.snd x i)) ∧
      (∀ᵐ x ∂volume.restrict d.domain.carrier,
        ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          HasDerivAt
            (fun t => τ⁻¹ * ∫ s in Ioi t,
              (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ))
            ((τ⁻¹ * (∫ s in Ioi t,
              (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ)) -
                (lambda * uOne (x,t) - uLambda (x,t))) / τ) t) ∧
      ∃ G : Space n × ℝ → HilbertVec n,
        MemLp G p.q (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier] fun x => G (x,t)) ∧
        (∀ t, d.bottom < t →
          Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) *
            (lambda * uOne z - uLambda z))
            ((volume.restrict d.domain.carrier).prod (volume.restrict (Ioi t))) ∧
          Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • G z)
            ((volume.restrict d.domain.carrier).prod (volume.restrict (Ioi t))) ∧
          ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
            W = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s
              ∂volume.restrict (Ioi t) ∧
            W.val.fst = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.fst
              ∂volume.restrict (Ioi t) ∧
            W.val.snd = ∫ s, (τ⁻¹ * Real.exp ((t-s)/τ)) • (w s).val.snd
              ∂volume.restrict (Ioi t) ∧
            W.val.fst =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
              (fun x => τ⁻¹ * (∫ s in Ioi t,
                (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ))) ∧
            W.val.snd =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
              (fun x => ∫ s in Ioi t,
                (τ⁻¹ * Real.exp ((t-s)/τ)) • G (x,s)) ∧
            FunctionSpaces.HasWeakGradientOn d.domain.carrier
            (fun x => τ⁻¹ * (∫ s in Ioi t,
                (lambda * uOne (x,s) - uLambda (x,s)) * Real.exp ((t-s)/τ)))
              (fun x i => (∫ s in Ioi t,
                (τ⁻¹ * Real.exp ((t-s)/τ)) • G (x,s)) i)) ∧
        ∀ a c : ℝ, d.bottom < a → a < c →
          Tendsto (fun σ : ℝ => eLpNorm
            (fun t => (∫ s in Ioi t,
              (σ⁻¹ * Real.exp ((t-s)/σ)) • w s) - w t)
            p.q (volume.restrict (Ioo a c))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let _ : MeasurableSpace (FunctionSpaces.ZeroTraceClass p d.domain.geometry.1) :=
    borel _
  let _ : BorelSpace (FunctionSpaces.ZeroTraceClass p d.domain.geometry.1) := ⟨rfl⟩
  obtain ⟨uOne,uLambda,huOne,huLambda,w,hw,hval,hgrad,hderiv,havgProfile⟩ :=
    actual_q_global_profile hn p hp d lambda hlambda hτ
  let q : Space n × ℝ → ℝ := fun z => lambda * uOne z - uLambda z
  obtain ⟨aOne,haOne,hψOne,vOne,HOne,hvOne,hweakOne,hboundOne,
    _hinitialOne,hcohOne,_hidentityOne,_hsupportOne,_hmassOne,_hfiniteOne,
    hEnergyOne,_hEnergyBoundOne,_hzeroOne,hprofilesOne⟩ :=
      PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dOne.domain dOne.bottom
        (GeneralReference.compactObstacle dOne)
  obtain ⟨aLambda,haLambda,hψLambda,vLambda,HLambda,hvLambda,hweakLambda,
    hboundLambda,_hinitialLambda,hcohLambda,_hidentityLambda,_hsupportLambda,
    _hmassLambda,_hfiniteLambda,hEnergyLambda,_hEnergyBoundLambda,
    _hzeroLambda,hprofilesLambda⟩ :=
      PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dLambda.domain dLambda.bottom
        (GeneralReference.compactObstacle dLambda)
  obtain ⟨uOneP,huOneP,_hsOneP,_hwOneP,hnonnegOneP,hboundOneP,_hzeroOneP,
    _hstripOneP,_hoffOneP⟩ :=
      balayage_properties hn p (Or.inr hp) dOne.domain dOne.bottom
        (GeneralReference.compactObstacle dOne)
  obtain ⟨uLambdaP,huLambdaP,_hsLambdaP,_hwLambdaP,hnonnegLambdaP,
    hboundLambdaP,_hzeroLambdaP,_hstripLambdaP,_hoffLambdaP⟩ :=
      balayage_properties hn p (Or.inr hp) dLambda.domain dLambda.bottom
        (GeneralReference.compactObstacle dLambda)
  have hOneEq (z : GeneralReference.continuation dOne.domain dOne.bottom) :
      uOne z.val = vOne z.val := by
    apply EReal.coe_injective
    exact (huOne z).trans (hvOne z).symm
  have hLambdaEq (z : GeneralReference.continuation dLambda.domain dLambda.bottom) :
      uLambda z.val = vLambda z.val := by
    apply EReal.coe_injective
    exact (huLambda z).trans (hvLambda z).symm
  have hOneRange : ∀ z, (GeneralReference.compactObstacle dOne).function z ≤ 1 := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dOne, hz]
  have hLambdaRange : ∀ z,
      (GeneralReference.compactObstacle dLambda).function z ≤ lambda := by
    intro z
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, dLambda, hz, hlambda.1.le]
  have huOnePRange : ∀ z ∈ GeneralReference.continuation dOne.domain dOne.bottom,
      0 ≤ uOneP z ∧ uOneP z ≤ 1 := by
    intro z hz
    exact ⟨hnonnegOneP z hz, hboundOneP 1 hOneRange z hz⟩
  have huLambdaPRange : ∀ z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom,
      0 ≤ uLambdaP z ∧ uLambdaP z ≤ lambda := by
    intro z hz
    exact ⟨hnonnegLambdaP z hz, hboundLambdaP lambda hLambdaRange z hz⟩
  have hqBound : ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      |q z| ≤ lambda := by
    intro z hz
    have hzOne : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa only [dOne, GeneralReference.continuation] using hz
    have hzLambda : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa only [dLambda, GeneralReference.continuation] using hz
    have h1 := huOnePRange z hzOne
    have hL := huLambdaPRange z hzLambda
    have hOnePEq : uOne z = uOneP z := by
      apply EReal.coe_injective
      exact (huOne ⟨z,hzOne⟩).trans (huOneP ⟨z,hzOne⟩).symm
    have hLambdaPEq : uLambda z = uLambdaP z := by
      apply EReal.coe_injective
      exact (huLambda ⟨z,hzLambda⟩).trans (huLambdaP ⟨z,hzLambda⟩).symm
    have h1' : 0 ≤ uOne z ∧ uOne z ≤ 1 := by rw [hOnePEq]; exact h1
    have hL' : 0 ≤ uLambda z ∧ uLambda z ≤ lambda := by rw [hLambdaPEq]; exact hL
    have hmul0 : 0 ≤ lambda * uOne z := mul_nonneg hlambda.1.le h1'.1
    have hmul1 : lambda * uOne z ≤ lambda := by
      nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr h1'.2)]
    have hqv : |lambda * uOne z - uLambda z| ≤ lambda := by
      apply abs_le.mpr
      constructor <;> nlinarith [hmul0, hmul1, hL'.1, hL'.2]
    simpa only [q] using hqv
  let G : Space n × ℝ → HilbertVec n := fun z => lambda • HOne z - HLambda z
  have hGmeas : AEStronglyMeasurable G
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
    have hU : GeneralReference.continuation dOne.domain dOne.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dOne]
    have hL : GeneralReference.continuation dLambda.domain dLambda.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dLambda]
    rw [← hU] at hcohOne
    rw [← hL] at hcohLambda
    exact (hcohOne.1.const_smul lambda).sub hcohLambda.1
  have hHOneMem : MemLp HOne p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
    have hU : GeneralReference.continuation dOne.domain dOne.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dOne]
    rw [hU]
    exact (integrable_norm_rpow_iff hcohOne.1 p.q_ne_zero p.q_lt_top.ne).mp
      (by simpa only [p.q_toReal] using hEnergyOne)
  have hHLambdaMem : MemLp HLambda p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
    have hL : GeneralReference.continuation dLambda.domain dLambda.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dLambda]
    rw [hL]
    exact (integrable_norm_rpow_iff hcohLambda.1 p.q_ne_zero p.q_lt_top.ne).mp
      (by simpa only [p.q_toReal] using hEnergyLambda)
  have hGmem : MemLp G p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) :=
    (hHOneMem.const_smul lambda).sub hHLambdaMem
  have hGint : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
    have h := hGmem.norm_rpow p.q_ne_zero p.q_lt_top.ne
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using h)
  have hmeasure :
      (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict (GeneralReference.continuation d.domain d.bottom) := by
    change (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
      volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcontinuationSet :
      GeneralReference.continuation d.domain d.bottom =
        d.domain.carrier ×ˢ Ioi d.bottom := rfl
  have hGsection : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => G (x,t) := by
    let J : ℕ → Set ℝ := fun j => Ioo d.bottom (d.bottom + (j:ℝ) + 1)
    have hcover : (⋃ j, J j) = Ioi d.bottom := by
      ext t
      constructor
      · intro ht
        obtain ⟨j,hj⟩ := mem_iUnion.mp ht
        exact hj.1
      · intro ht
        obtain ⟨j,hj⟩ := exists_nat_gt (t-d.bottom)
        apply mem_iUnion.mpr
        refine ⟨j, ?_⟩
        dsimp [J]
        exact ⟨ht, by linarith⟩
    rw [← hcover, ae_restrict_iUnion_iff]
    intro j
    let T : ℝ := d.bottom + (j:ℝ) + 1
    have hT : d.bottom < T := by
      dsimp [T]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    obtain ⟨wOneT,_hwOneT,hvalueOneT,hgradientOneT⟩ := hprofilesOne T hT
    obtain ⟨wLambdaT,_hwLambdaT,hvalueLambdaT,hgradientLambdaT⟩ :=
      hprofilesLambda T hT
    let wT : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
      fun s => lambda • wOneT s - wLambdaT s
    have hscalarT : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((wT t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => q (x,t) := by
      filter_upwards [hvalueOneT,hvalueLambdaT,
        ae_restrict_mem measurableSet_Ioo] with t h1 hL ht
      filter_upwards [Lp.coeFn_sub (lambda • (wOneT t).val.fst) (wLambdaT t).val.fst,
        Lp.coeFn_smul lambda (wOneT t).val.fst, h1, hL,
        ae_restrict_mem d.domain.geometry.1.measurableSet] with x hsub hsm h1x hLx hx
      change (lambda • (wOneT t).val.fst - (wLambdaT t).val.fst) x = q (x,t)
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1x, hLx]
      dsimp [q]
      have hOneEq' : uOne (x,t) = vOne (x,t) :=
        hOneEq ⟨(x,t), by simp [GeneralReference.continuation, dOne, hx, ht.1]⟩
      have hLambdaEq' : uLambda (x,t) = vLambda (x,t) :=
        hLambdaEq ⟨(x,t), by simp [GeneralReference.continuation, dLambda, hx, ht.1]⟩
      rw [hOneEq', hLambdaEq']
    have hscalarGlobal : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => q (x,t) := by
      have hsub : Ioo d.bottom T ⊆ Ioi d.bottom := fun _ ht => ht.1
      exact hval.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
    have hclassEq : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T), wT t = w t := by
      filter_upwards [hscalarT,hscalarGlobal] with t hTq hq
      apply FunctionSpaces.ZeroTraceClass.value_injective p d.domain.geometry.1
      apply Lp.ext
      filter_upwards [hTq,hq] with x hxT hx
      exact hxT.trans hx.symm
    have hclassGrad : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((wT t).val.snd : Space n → HilbertVec n) =ᵐ[
          FunctionSpaces.spatialMeasure d.domain.carrier] fun x => G (x,t) := by
      filter_upwards [hgradientOneT,hgradientLambdaT] with t h1 hL
      filter_upwards [Lp.coeFn_sub (lambda • (wOneT t).val.snd) (wLambdaT t).val.snd,
        Lp.coeFn_smul lambda (wOneT t).val.snd, h1, hL] with x hsub hsm h1x hLx
      change (lambda • (wOneT t).val.snd - (wLambdaT t).val.snd) x = G (x,t)
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1x, hLx]
    filter_upwards [hclassEq,hclassGrad] with t ht htg
    have htg' : ((wT t).val.snd : Space n → HilbertVec n) =ᵐ[
        volume.restrict d.domain.carrier] fun x => G (x,t) := by
      simpa only [FunctionSpaces.spatialMeasure] using htg
    have hst : (wT t).val.snd = (w t).val.snd :=
      congrArg (fun Z : FunctionSpaces.ZeroTraceClass p
        d.domain.geometry.1 => Z.val.snd) ht
    rw [← hst]
    exact htg'
  have hqmeas : AEStronglyMeasurable q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
    have hU : GeneralReference.continuation dOne.domain dOne.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dOne]
    have hL : GeneralReference.continuation dLambda.domain dLambda.bottom =
        GeneralReference.continuation d.domain d.bottom := by
      ext z
      simp [GeneralReference.continuation, dLambda]
    have hm1 := hweakOne.1.1
    have hmL := hweakLambda.1.1
    rw [hU] at hm1
    rw [hL] at hmL
    have hmv : AEStronglyMeasurable (fun z => lambda * vOne z - vLambda z)
        (volume.restrict (GeneralReference.continuation d.domain d.bottom)) :=
      (hm1.const_smul lambda).sub hmL
    have hcontMeas : MeasurableSet (GeneralReference.continuation d.domain d.bottom) := by
      rw [hcontinuationSet]
      exact d.domain.geometry.1.measurableSet.prod measurableSet_Ioi
    have hqeq : q =ᵐ[volume.restrict (GeneralReference.continuation d.domain d.bottom)]
        (fun z => lambda * vOne z - vLambda z) := by
      filter_upwards [ae_restrict_mem hcontMeas] with z hz
      have hzOne : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
        simpa [GeneralReference.continuation, dOne] using hz
      have hzLambda : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
        simpa [GeneralReference.continuation, dLambda] using hz
      have hu1 := hOneEq ⟨z,hzOne⟩
      have huL := hLambdaEq ⟨z,hzLambda⟩
      dsimp [q]
      rw [hu1, huL]
    exact hmv.congr hqeq.symm
  have hqmeasProd : AEStronglyMeasurable q
      (volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)) := by
    simpa only [hcontinuationSet] using hqmeas
  have hGmeasProd : AEStronglyMeasurable G
      (volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)) := by
    simpa only [hcontinuationSet] using hGmeas
  have hGintProd : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)) := by
    simpa only [hcontinuationSet] using hGint
  have hqweighted (t : ℝ) (ht : d.bottom < t) :
      Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * q z)
        ((volume.restrict d.domain.carrier).prod (volume.restrict (Ioi t))) := by
    have hbound : ∀ z ∈ d.domain.carrier ×ˢ Ioi d.bottom, |q z| ≤ lambda :=
      hqBound
    exact Capacity.Internal.Necessity.exponential_future_value_integrable
      d.domain.carrier d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom lambda
      q hqmeasProd hbound hτ ht.le
  have hGweighted (t : ℝ) (ht : d.bottom < t) :
      Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • G z)
        ((volume.restrict d.domain.carrier).prod (volume.restrict (Ioi t))) := by
    exact Capacity.Internal.Necessity.exponential_future_gradient_integrable p
      d.domain.carrier d.domain.geometry.2.2.1 d.bottom G
      hGmeasProd hGintProd hτ ht.le
  refine ⟨uOne,uLambda,huOne,huLambda,w,hw,hval,hgrad,hderiv,G,hGmem,hGsection,?_⟩
  refine ⟨?_,?_⟩
  · intro t ht
    have hu := hqweighted t ht
    have hG := hGweighted t ht
    have hsec : ∀ᵐ s ∂volume.restrict (Ioi t),
        (((w s).val.fst : Space n → ℝ) =ᵐ[volume.restrict d.domain.carrier]
          fun x => q (x,s)) ∧
        (((w s).val.snd : Space n → HilbertVec n) =ᵐ[
          volume.restrict d.domain.carrier] fun x => G (x,s)) := by
      have hsub : Ioi t ⊆ Ioi d.bottom := fun _ hs => ht.trans hs
      filter_upwards [hval.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)),
        hGsection.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with s hs hgs
      exact ⟨hs,hgs⟩
    obtain ⟨W,hW,hvalW,hgradW,hweakW⟩ :=
      Capacity.Internal.Necessity.zeroTrace_forward_exponential_of_global_profile
        p d.domain.geometry.1 d.domain.geometry.2.2.1 τ t hτ
        w (hw.mono_measure (Measure.restrict_mono_set volume (fun _ hs => ht.trans hs)))
        q G hu hG hsec
    obtain ⟨W₀,hW₀,hval₀,hgrad₀,_hweak₀⟩ := havgProfile t ht
    have hWEq : W = W₀ := by rw [hW,hW₀]
    refine ⟨hu,hG,W,hW,?_,?_,hvalW,hgradW,hweakW⟩
    · rw [hWEq]
      exact hval₀
    · rw [hWEq]
      exact hgrad₀
  · intro a c hba hac
    exact PParabolic.FunctionSpaces.Evolution.tendsto_forward_exponential_average
      (X := FunctionSpaces.ZeroTraceClass p d.domain.geometry.1) p hba hac w hw

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
