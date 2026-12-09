/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
import PParabolic.Obstacle.Reduction.StationaryCapComparison
import PParabolic.Obstacle.Reduction.InitialZeroStrip
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension

/-! Boundary collar truncation for obstacle balayage on reference domains. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private theorem stationary_cap_boundary_collar {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b a c ε : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hε : 0 < ε)
    (v : Space n → ℝ) (hvcont : ContinuousOn v (closure D.carrier))
    (hvboundary : ∀ x ∈ frontier D.carrier, v x = 0)
    (hvnonneg : ∀ x ∈ closure D.carrier, 0 ≤ v x)
    (W : Space n × ℝ → EReal)
    (hW : W = fun z => ((min a (c * v z.1) : ℝ) : EReal)) :
    ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
      ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
        (0 : EReal) ≤ W (x, t) ∧ W (x, t) < ε := by
  have hclosureCompact : IsCompact (closure D.carrier) :=
    D.geometry.2.2.1.isCompact_closure
  have hvuniform : UniformContinuousOn v (closure D.carrier) :=
    hclosureCompact.uniformContinuousOn_of_continuous hvcont
  let η : ℝ := ε / (c + 1)
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hvuniform η hη
  let N : Set (Space n) :=
    ⋃ y : {y : Space n // y ∈ frontier D.carrier}, Metric.ball y.1 δ
  have hNopen : IsOpen N := isOpen_iUnion fun y => Metric.isOpen_ball
  have hfront : frontier D.carrier ⊆ N := by
    intro x hx
    change x ∈ ⋃ y : {y : Space n // y ∈ frontier D.carrier}, Metric.ball y.1 δ
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  refine ⟨N, hNopen, hfront, ?_⟩
  intro x hxD hxN t _ht
  have hxclosure : x ∈ closure D.carrier := subset_closure hxD
  obtain ⟨y, hxy⟩ := Set.mem_iUnion.mp hxN
  have hyclosure : y.1 ∈ closure D.carrier := frontier_subset_closure y.2
  have hdist : dist x y.1 < δ := Metric.mem_ball.mp hxy
  have hvsmallAbs : |v x| < η := by
    simpa [Real.dist_eq, hvboundary y.1 y.2] using
      hclose x hxclosure y.1 hyclosure hdist
  have hvsmall : v x < η := by
    rw [abs_of_nonneg (hvnonneg x hxclosure)] at hvsmallAbs
    exact hvsmallAbs
  have hfrac : c / (c + 1) < 1 := by
    apply (div_lt_one (by positivity)).2
    linarith
  have hcv : c * v x < ε := by
    have hmul : c * v x ≤ c * η := mul_le_mul_of_nonneg_left hvsmall.le hc
    have hbound : c * η < ε := by
      calc
        c * η = ε * (c / (c + 1)) := by dsimp [η]; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
        _ = ε := by ring
    exact lt_of_le_of_lt hmul hbound
  have hminNonneg : 0 ≤ min a (c * v x) :=
    le_min ha (mul_nonneg hc (hvnonneg x hxclosure))
  have hminSmall : min a (c * v x) < ε :=
    lt_of_le_of_lt (min_le_right a (c * v x)) hcv
  constructor
  · rw [hW]
    change (0 : EReal) ≤ ((min a (c * v x) : ℝ) : EReal)
    exact_mod_cast hminNonneg
  · rw [hW]
    change ((min a (c * v x) : ℝ) : EReal) < (ε : EReal)
    exact_mod_cast hminSmall

private theorem truncation_profile {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ) (hweak : IsWeakSupersolution p
      (GeneralReference.continuation D b) u)
    (hunonneg : ∀ z : GeneralReference.continuation D b, 0 ≤ u z.val)
    (ε : ℝ) (hε : 0 < ε)
    (N : Set (Space n)) (hNopen : IsOpen N)
    (hfront : frontier D.carrier ⊆ N)
    (hcollar : ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → u (x, t) < ε)
    (δ : ℝ) (hδ : 0 < δ)
    (hstrip : ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) :
    ∀ T : ℝ, b < T →
      ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier] fun x => max (u (x, t) - ε) 0 := by
  intro T hT
  let c : ℝ := b + δ / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hcb : c < b + δ := by dsimp [c]; linarith
  by_cases hcT : c < T
  · let K : Set (Space n) := closure D.carrier \ N
    have hclosureCompact : IsCompact (closure D.carrier) :=
      D.geometry.2.2.1.isCompact_closure
    have hKcompact : IsCompact K := by
      apply hclosureCompact.of_isClosed_subset
      · exact isClosed_closure.inter hNopen.isClosed_compl
      · exact inter_subset_left
    have hKD : K ⊆ D.carrier := by
      intro x hx
      by_contra hxD
      have hxfront : x ∈ frontier D.carrier := by
        rw [D.geometry.1.frontier_eq]
        exact ⟨hx.1, hxD⟩
      exact hx.2 (hfront hxfront)
    have hnotK (x : Space n) (hxD : x ∈ D.carrier) (hxK : x ∉ K) : x ∈ N := by
      by_contra hxN
      exact hxK ⟨subset_closure hxD, hxN⟩
    obtain ⟨E, hEopen, hKE, hEsub, hEcompact⟩ :=
      exists_open_between_and_isCompact_closure hKcompact D.geometry.1 hKD
    have hED : E ⊆ D.carrier := fun x hx => hEsub (subset_closure hx)
    have hEb : Bornology.IsBounded E := hEcompact.isBounded.subset subset_closure
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
        hKcompact hEopen hKE
    have hχK (x : Space n) (hx : x ∈ K) : χ x = 1 :=
      subset_of_mem_nhdsSet hχone hx
    have hclosedCylinder (E : Set (Space n)) :
        closure (spaceTimeCylinder E c T) = closure E ×ˢ Icc c T := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hcT.ne]
    have hQcompact : IsCompact (closure (spaceTimeCylinder E c T)) := by
      rw [hclosedCylinder]
      exact hEcompact.prod isCompact_Icc
    have hQsubset : closure (spaceTimeCylinder E c T) ⊆
        GeneralReference.continuation D b := by
      rw [hclosedCylinder]
      change closure E ×ˢ Icc c T ⊆ D.carrier ×ˢ Ioi b
      intro z hz
      exact ⟨hEsub hz.1, lt_of_lt_of_le hbc hz.2.1⟩
    have hlocal := hweak.1
    unfold Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev at hlocal
    obtain ⟨z, hzMem, hzvalue⟩ :=
      hlocal.2 E hEopen c T hcT hQcompact hQsubset
    have htime : MemLp z p.q (volume.restrict (Ioo c T)) := hzMem
    let cut : ℝ → FunctionSpaces.DirichletSpace hn p hEopen hEb := fun t =>
      FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier
        hn hEb χ (hχ.of_le (by norm_num)) hcχ hsχ (z t)
    have hcutMem : MemLp cut p.q (volume.restrict (Ioo c T)) :=
      (FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier
        hn hEb χ (hχ.of_le (by norm_num)) hcχ hsχ).comp_memLp' htime
    obtain ⟨_threshold, truncated, _thresholdAE, htruncatedMem, htruncated⟩ :=
      FunctionSpaces.DirichletSpace.exists_positivePart_memLp cut hcutMem hε.le
    let extend : FunctionSpaces.DirichletSpace hn p hEopen hEb →L[ℝ]
        FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
      FunctionSpaces.DirichletSpace.zeroExtension (hoD := D.geometry.1)
        (hbD := D.geometry.2.2.1) hED
    let toZero : FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 →L[ℝ]
        FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      (FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).toContinuousLinearMap
    let wp : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      fun t => toZero (extend (truncated t))
    have hwpMem : MemLp wp p.q (volume.restrict (Ioo c T)) :=
      (toZero.comp extend).comp_memLp' htruncatedMem
    have hcutValue (t : ℝ) :
        (cut t).scalarLp =ᵐ[FunctionSpaces.spatialMeasure E]
          fun x => χ x * (z t).val.fst x := by
      change (FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement
        hn hEb χ (hχ.of_le (by norm_num)) hcχ hsχ (z t)).scalarLp =ᵐ[
          FunctionSpaces.spatialMeasure E] fun x => χ x * (z t).val.fst x
      exact FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae
        hn hEb χ (hχ.of_le (by norm_num)) hcχ hsχ (z t)
    have hwpValue (t : ℝ) (ht : b < t)
        (hzt : (z t).val.fst =ᵐ[FunctionSpaces.spatialMeasure E]
          fun x => u (x, t)) :
        ((wp t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - ε) 0 := by
      have hinner : (truncated t).scalarLp =ᵐ[FunctionSpaces.spatialMeasure E]
          fun x => max ((cut t).scalarLp x - ε) 0 := (htruncated t).1
      have hext : ((wp t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          E.indicator (truncated t).scalarLp := by
        change (extend (truncated t)).scalarLp =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          E.indicator (truncated t).scalarLp
        exact FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae
          (hoD := D.geometry.1) (hbD := D.geometry.2.2.1) hED (truncated t)
      have hEqE : (truncated t).scalarLp =ᵐ[FunctionSpaces.spatialMeasure E]
          fun x => max (u (x, t) - ε) 0 := by
        filter_upwards [hinner, hcutValue t, hzt,
          ae_restrict_mem hEopen.measurableSet] with x hxtr hxcut hzu hxE
        by_cases hxK : x ∈ K
        · rw [hxtr, hxcut, hzu, hχK x hxK, one_mul]
        · have hxD : x ∈ D.carrier := hED hxE
          have hxN : x ∈ N := hnotK x hxD hxK
          have hux : u (x, t) < ε := hcollar x hxD hxN t ht
          have hχx : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨(hχ01 x).1, (hχ01 x).2⟩
          have hscaled : χ x * u (x, t) ≤ u (x, t) := by
            calc
              χ x * u (x, t) ≤ 1 * u (x, t) :=
                mul_le_mul_of_nonneg_right hχx.2
                  (hunonneg ⟨(x, t), ⟨hED hxE, ht⟩⟩)
              _ = u (x, t) := one_mul _
          rw [hxtr, hxcut, hzu]
          simp only [max_eq_right (sub_nonpos.mpr (hscaled.trans_lt hux).le)]
          simp only [max_eq_right (sub_nonpos.mpr hux.le)]
      have hEqVol : ∀ᵐ x ∂volume,
          x ∈ E → E.indicator (truncated t).scalarLp x = max (u (x, t) - ε) 0 := by
        have h := (ae_restrict_iff' hEopen.measurableSet).1 hEqE
        filter_upwards [h] with x hx hxE
        rw [indicator_of_mem hxE]
        exact hx hxE
      have hEqD : ∀ᵐ x ∂FunctionSpaces.spatialMeasure D.carrier,
          E.indicator (truncated t).scalarLp x = max (u (x, t) - ε) 0 := by
        apply (ae_restrict_iff' D.geometry.1.measurableSet).2
        filter_upwards [hEqVol] with x hx hxD
        by_cases hxE : x ∈ E
        · exact hx hxE
        · have hxK : x ∉ K := fun hxK => hxE (hKE hxK)
          have hxN : x ∈ N := hnotK x hxD hxK
          have hux : u (x, t) < ε := hcollar x hxD hxN t ht
          simp [Set.indicator_of_notMem hxE, max_eq_right (sub_nonpos.mpr hux.le)]
      exact hext.trans hEqD
    have hwpValueAE : ∀ᵐ t ∂volume.restrict (Ioo c T),
        ((wp t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - ε) 0 := by
      filter_upwards [hzvalue, ae_restrict_mem measurableSet_Ioo] with t hzt ht
      exact hwpValue t (lt_trans hbc ht.1) hzt
    let w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      (Ioo c T).indicator wp
    have hwhole : MemLp w p.q volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo).2 hwpMem
    have hwMem : MemLp w p.q (volume.restrict (Ioo b T)) := hwhole.restrict _
    have hwVal : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - ε) 0 := by
      have hwpValVol : ∀ᵐ t ∂volume,
          t ∈ Ioo c T →
            ((wp t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
              fun x => max (u (x, t) - ε) 0 :=
        (ae_restrict_iff' measurableSet_Ioo).1 hwpValueAE
      have hwpValFin : ∀ᵐ t ∂volume.restrict (Ioo b T),
          t ∈ Ioo c T →
            ((wp t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
              fun x => max (u (x, t) - ε) 0 := by
        apply (ae_restrict_iff' measurableSet_Ioo).2
        filter_upwards [hwpValVol] with t ht _
        exact ht
      filter_upwards [hwpValFin, ae_restrict_mem measurableSet_Ioo] with t hprof ht
      by_cases htc : t ∈ Ioo c T
      · simpa [w, htc] using hprof htc
      · have htle : t ≤ c := le_of_not_gt (fun hct => htc ⟨hct, ht.2⟩)
        have hzero : ∀ x ∈ D.carrier, max (u (x, t) - ε) 0 = 0 := by
          intro x hx
          have htime : t ∈ Ioo b (b + δ) := ⟨ht.1, by linarith [htle, hcb]⟩
          rw [hstrip x hx t htime]
          change max ((0 : ℝ) - ε) 0 = 0
          exact max_eq_right (by linarith)
        have hwzero : w t = 0 := by
          simp [w, htc]
        rw [hwzero]
        filter_upwards [Lp.coeFn_zero ℝ p.q
          (FunctionSpaces.spatialMeasure D.carrier),
          ae_restrict_mem D.geometry.1.measurableSet] with x hxzero hx
        simpa only [ZeroMemClass.coe_zero, WithLp.zero_fst, Pi.zero_apply,
          hzero x hx] using hxzero
    exact ⟨w, hwMem, hwVal⟩
  · refine ⟨fun _ => 0, MemLp.zero, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htime : t ∈ Ioo b (b + δ) := by
      refine ⟨ht.1, ?_⟩
      have hTc : T ≤ c := le_of_not_gt hcT
      have htc : t ≤ c := (le_of_lt ht.2).trans hTc
      linarith [htc, hcb]
    have hmax : ∀ x ∈ D.carrier, max (u (x, t) - ε) 0 = 0 := by
      intro x hx
      rw [hstrip x hx t htime]
      exact max_eq_right (by linarith)
    filter_upwards [Lp.coeFn_zero ℝ p.q
      (FunctionSpaces.spatialMeasure D.carrier),
      ae_restrict_mem D.geometry.1.measurableSet] with x hxzero hx
    simpa only [ZeroMemClass.coe_zero, WithLp.zero_fst, Pi.zero_apply,
      hmax x hx] using hxzero

/-- (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `subsec:penalization`): for the same canonical
balayage representative, every positive truncation vanishes on one spatial boundary collar
uniformly for all future times, and each finite horizon has a genuine zero-trace Sobolev
profile. The proof uses the stationary Poisson cap, the initial zero strip, local Sobolev
profiles, a compactly supported spatial cutoff, and the compact-support zero-trace conversion. -/
theorem obstacle_boundary_truncation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      IsWeakSupersolution p (GeneralReference.continuation D b) u ∧
      (∀ z : GeneralReference.continuation D b, 0 ≤ u z.val) ∧
      (∀ c : ℝ, (∀ y : Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : GeneralReference.continuation D b, u z.val ≤ c) ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
          (∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → max (u (x, t) - ε) 0 = 0) ∧
          ∀ T : ℝ, b < T →
            ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
              MemLp w p.q (volume.restrict (Ioo b T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo b T),
                ((w t).val.fst : Space n → ℝ) =ᵐ[
                  FunctionSpaces.spatialMeasure D.carrier]
                  fun x => max (u (x, t) - ε) 0) := by
  obtain ⟨u, hucoe, husuper, huweak, hunonneg, hubound,
      a, ha, hψa, _B, v, c, W, _htrace, _hpoisson, _hva, hvcont,
      hvboundary, hvnonneg, _hvpos, hc, hWform, _hWweak, _hWcont,
      _hWsuper, _hWnonneg, _hWdom, _hWboundary, huW⟩ :=
    obstacle_cap_comparison hn p hp D b ψ
  obtain ⟨u₀, hu₀coe, _hu₀super, _hu₀weak, _hu₀nonneg, _hu₀bound,
      δ, _a₀, _V, hδ, _ha₀, _hVeq, _hVsuper, _hVmajor, hstrip₀⟩ :=
    obstacle_initial_strip hn p hp D b ψ
  have huEq (z : GeneralReference.continuation D b) : u z.val = u₀ z.val := by
    apply EReal.coe_injective
    rw [hucoe z, hu₀coe z]
  have hstrip : ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0 := by
    intro x hx t ht
    have hz : (x, t) ∈ GeneralReference.continuation D b := ⟨hx, ht.1⟩
    rw [huEq ⟨(x, t), hz⟩]
    exact hstrip₀ (x, t) ⟨hx, ht⟩
  refine ⟨u, hucoe, huweak, hunonneg, hubound, ⟨δ, hδ, hstrip⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hNopen, hfront, hcap⟩ :=
    stationary_cap_boundary_collar D b a c ε ha hc hε v hvcont
      hvboundary hvnonneg W hWform
  have hcollarε : ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → u (x, t) < ε := by
    intro x hx hxN t ht
    have hW := hcap x hx hxN t (by linarith)
    have hz : (x, t) ∈ GeneralReference.continuation D b := ⟨hx, ht⟩
    have hle : (u (x, t) : EReal) ≤ W (x, t) := (huW ⟨(x, t), hz⟩).2
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle hW.2)
  refine ⟨N, hNopen, hfront, ?_, ?_⟩
  · intro x hx hxN t ht
    exact max_eq_right (sub_nonpos.mpr (hcollarε x hx hxN t ht).le)
  · exact truncation_profile hn p D b u huweak hunonneg ε hε N hNopen hfront
      hcollarε δ hδ hstrip

end PParabolic.GeneralReference
