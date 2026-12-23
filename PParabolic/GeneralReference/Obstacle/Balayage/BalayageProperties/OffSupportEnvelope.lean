/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Reduction.ContinuousEnvelope

import PParabolic.Capacity.CountableSelectionSource
import PParabolic.Regularity.API.BoundedSupersolutionLimits
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification

/-! Full superparabolic majorants and the weak representative for the
`BalayageProperties` off-support envelope proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.BalayageProperties

private theorem c1_full_majorant_superparabolic_congr_on {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {v w : Space n × ℝ → EReal}
    (hv : IsSuperparabolic p U v) (he : EqOn v w U) : IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hcont hpara ?_ z hz
    intro y hy
    rw [he (hbox (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy

/-- One bounded decreasing sequence of genuine full superparabolic majorants has
lower regularization equal to the literal balayage, and its same-family weak
limit agrees almost everywhere with the canonical real representative. (manuscript, `def:reduction`) (arXiv:2610.26466v1, `subsec:capacity-foundations`) -/
theorem full_majorant_family {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ z : Space n × ℝ, ψ.function z ≤ A) ∧
    ∃ v : ℕ → Space n × ℝ → EReal,
    ∃ g : Space n × ℝ → EReal,
    ∃ u₀ : ℕ → Space n × ℝ → ℝ,
    ∃ u uCan : Space n × ℝ → ℝ,
    ∃ H : Space n × ℝ → HilbertVec n,
      (∀ j, IsSuperparabolic p (GeneralReference.continuation D b) (v j)) ∧
      (∀ (j : ℕ) (z : Space n × ℝ), z ∈ GeneralReference.continuation D b →
        (0 : EReal) ≤ v j z ∧ v j z ≤ (A : EReal) ∧ (ψ.function z : EReal) ≤ v j z) ∧
      (∀ z ∈ GeneralReference.continuation D b,
        Antitone (fun j => v j z) ∧ g z = ⨅ j, v j z) ∧
      (∀ z : GeneralReference.continuation D b,
        Analysis.Comparison.lowerRegularization (GeneralReference.continuation D b) g z.val =
          GeneralReference.balayage p D b ψ z) ∧
      (∀ (j : ℕ) (z : Space n × ℝ), z ∈ GeneralReference.continuation D b →
        (u₀ j z : EReal) = v j z) ∧
      (∀ z ∈ GeneralReference.continuation D b, (u z : EReal) = g z) ∧
      (∀ z : GeneralReference.continuation D b,
        Tendsto (fun j => u₀ j z.val) atTop (𝓝 (u z.val))) ∧
      (∀ j, IsWeakSupersolution p (GeneralReference.continuation D b) (u₀ j)) ∧
      IsWeakSupersolutionWith p (GeneralReference.continuation D b) u H ∧
      (∀ᵐ z ∂volume.restrict (GeneralReference.continuation D b), u z = uCan z) ∧
      (∀ z : GeneralReference.continuation D b, (uCan z.val : EReal) = GeneralReference.balayage p D b ψ z) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  obtain ⟨A, hA, hψA, _hfinite, _hfiniteAll⟩ :=
    PParabolic.GeneralReference.exists_finite_balayage_bounds hn p hp D b ψ
  have hψU : ∀ z ∈ U, 0 ≤ ψ.function z ∧ ψ.function z ≤ A := by
    intro z hz
    exact ⟨ψ.nonneg z, hψA z⟩
  obtain ⟨_f, vE, gE, _hf, _hvIndex, hvMajorant, hselection, hsourceEnvelope⟩ :=
    PParabolic.Capacity.Internal.Comparison.bounded_reduction_countable_selection_source
      hn p U hU A hA ψ.function hψU
  obtain ⟨uCan, hCanEq, _hCanSuper, _hCanWeak, _hCanNonneg, _hCanBound⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  let v : ℕ → Space n × ℝ → EReal := vE
  let g : Space n × ℝ → EReal := gE
  let u₀ : ℕ → Space n × ℝ → ℝ := fun j z => (vE j z).toReal
  let u : Space n × ℝ → ℝ := fun z => (gE z).toReal
  have hvFinite (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      (u₀ j z : EReal) = vE j z := by
    dsimp [u₀]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top A) ((hvMajorant j).2 z hz))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le ((hvMajorant j).1.2 z hz).1))
  have hgBoundsE (z : Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ gE z ∧ gE z ≤ (A : EReal) := by
    rw [(hselection z hz).2.1]
    constructor
    · apply le_iInf
      intro j
      exact ((hvMajorant j).1.2 z hz).1
    · exact (iInf_le (fun j => vE j z) 0).trans ((hvMajorant 0).2 z hz)
  have huFinite (z : Space n × ℝ) (hz : z ∈ U) : (u z : EReal) = gE z := by
    dsimp [u, g]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top A) (hgBoundsE z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hgBoundsE z hz).1))
  have hvBounds (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ u₀ j z ∧ u₀ j z ≤ A := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hvFinite j z hz]
      simpa only [EReal.coe_zero] using ((hvMajorant j).1.2 z hz).1
    · apply EReal.coe_le_coe_iff.mp
      rw [hvFinite j z hz]
      exact (hvMajorant j).2 z hz
  have hvSuper (j : ℕ) : IsSuperparabolic p U (fun z => (u₀ j z : EReal)) := by
    apply c1_full_majorant_superparabolic_congr_on (hvMajorant j).1.1
    intro z hz
    exact (hvFinite j z hz).symm
  have hlocal (j : ℕ) : ∀ z ∈ U,
      ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |u₀ j y| ≤ M := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, A, ?_⟩
    intro y hy
    rw [abs_of_nonneg (hvBounds j y hy.2).1]
    exact (hvBounds j y hy.2).2
  have hweak (j : ℕ) : IsWeakSupersolution p U (u₀ j) :=
    IsSuperparabolic.isWeakSupersolution hn p hp U hU (u₀ j) (hvSuper j) (hlocal j)
  have hRawExists (j : ℕ) :
      ∃ G : Space n × ℝ → HilbertVec n,
        IsWeakSupersolutionWith p U (u₀ j) G :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU (u₀ j)).mp
      (hweak j)
  let G : ℕ → Space n × ℝ → HilbertVec n := fun j => Classical.choose (hRawExists j)
  have hRawSeq (j : ℕ) : IsWeakSupersolutionWith p U (u₀ j) (G j) :=
    Classical.choose_spec (hRawExists j)
  have hAntitone (z : Space n × ℝ) (hz : z ∈ U) : Antitone (fun j => u₀ j z) := by
    intro i j hij
    apply EReal.coe_le_coe_iff.mp
    rw [hvFinite i z hz, hvFinite j z hz]
    exact (hselection z hz).1 hij
  have huLeV (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : u z ≤ u₀ j z := by
    apply EReal.coe_le_coe_iff.mp
    rw [huFinite z hz, hvFinite j z hz, (hselection z hz).2.1]
    exact iInf_le (fun j => vE j z) j
  have hTendstoPoint (z : Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => u₀ j z) atTop (𝓝 (u z)) := by
    apply tendsto_order.2
    constructor
    · intro c hc
      filter_upwards [] with j
      exact lt_of_lt_of_le hc (huLeV j z hz)
    · intro c hc
      have hltE : gE z < (c : EReal) := by
        have hlt : (u z : EReal) < (c : EReal) := EReal.coe_lt_coe_iff.mpr hc
        rw [huFinite z hz] at hlt
        exact hlt
      have hex : ∃ j, vE j z < (c : EReal) := by
        by_contra hnot
        have hall : ∀ j, (c : EReal) ≤ vE j z := by
          intro j
          exact le_of_not_gt (fun hj => hnot ⟨j, hj⟩)
        have hle : (c : EReal) ≤ gE z := by
          rw [(hselection z hz).2.1]
          exact le_iInf hall
        exact (not_lt_of_ge hle) hltE
      obtain ⟨j, hj⟩ := hex
      have hjR : u₀ j z < c := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hvFinite j z hz]
        exact hj
      filter_upwards [eventually_atTop.2 ⟨j, fun N hN =>
        lt_of_le_of_lt (hAntitone z hz hN) hjR⟩] with N hN
      exact hN
  have hBoundsAE : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ u₀ j z ∧ u₀ j z ≤ A := by
    intro j
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hvBounds j z hz
  have hLimitAE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => u₀ j z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hTendstoPoint z hz
  obtain ⟨H, hWithLimit, _hLimitDetails⟩ :=
    IsWeakSupersolutionWith.of_tendsto_ae_bounded (by omega : 1 ≤ n) p U hU A
      u₀ G u (fun j => hRawSeq j) hBoundsAE hLimitAE
  have hweakLimit : IsWeakSupersolution p U u :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mpr
      ⟨H, hWithLimit⟩
  have hlowerLimit : ∀ z ∈ U,
      ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, 0, ?_⟩
    have hrestrict : (volume.restrict U).restrict U = volume.restrict U :=
      Measure.restrict_restrict_of_subset subset_rfl
    rw [hrestrict]
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact (EReal.coe_le_coe_iff.mp ((huFinite y hy).symm ▸ (hgBoundsE y hy).1))
  have hCanonical :=
    Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p U hU u
      hweakLimit hlowerLimit
  obtain ⟨uStar, hStarRep, hStarSuper⟩ :=
    IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU u hweakLimit hlowerLimit
  have hStarLeV (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : uStar z ≤ vE j z := by
    have hOrderAE : (fun y => u y) ≤ᵐ[volume.restrict U] (u₀ j) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      apply EReal.coe_le_coe_iff.mp
      rw [huFinite y hy, hvFinite j y hy, (hselection y hy).2.1]
      exact iInf_le (fun j => vE j y) j
    have hcanonicalOrder :=
      Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae U hOrderAE ⟨z, hz⟩
    have hbridge := IsSuperparabolic.eq_essLiminf hn p hp U hU (u₀ j)
      (hvSuper j) (hlocal j)
    calc
      uStar z = essLiminf U u ⟨z, hz⟩ := hStarRep ⟨z, hz⟩
      _ ≤ essLiminf U (u₀ j) ⟨z, hz⟩ := hcanonicalOrder
      _ = (u₀ j z : EReal) := (hbridge z hz).2.symm
      _ = vE j z := hvFinite j z hz
  have hStarLeG (z : Space n × ℝ) (hz : z ∈ U) : uStar z ≤ gE z := by
    calc
      uStar z ≤ ⨅ j, vE j z := le_iInf (fun j => hStarLeV j z hz)
      _ = gE z := (hselection z hz).2.1.symm
  have hStarLeReal (z : Space n × ℝ) (hz : z ∈ U) :
      uStar z ≤ (u z : EReal) := by
    rw [huFinite z hz]
    exact hStarLeG z hz
  have hEnvelopeLsc :=
    Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU (fun y => (u y : EReal))
  have hOrdLeCanonical (z : GeneralReference.continuation D b) :
      Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val ≤
        essLiminf U u z := by
    unfold Analysis.Comparison.lowerRegularization
    refine iSup_le fun r => ?_
    let B := Analysis.Internal.Comparison.spaceTimeBall z.val r.val
    have hBmem : B ∈ 𝓝 z.val :=
      (Analysis.Internal.Comparison.isOpen_spaceTimeBall z.val r.val).mem_nhds
        (Analysis.Internal.Comparison.mem_spaceTimeBall_self z.val r.property.1)
    have hBmeas : MeasurableSet B :=
      (Analysis.Internal.Comparison.isOpen_spaceTimeBall z.val r.val).measurableSet
    have hBpoint : ∀ᵐ y ∂((volume.restrict U).restrict B),
        Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) z.val r.val ≤ (u y : EReal) := by
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact iInf_le (fun y : B => (u y.1 : EReal)) ⟨y, hy⟩
    have hess := le_essInf_of_ae_le _ hBpoint
    exact le_iSup_of_le B (le_iSup_of_le hBmem hess)
  have hRegularizationEq (z : Space n × ℝ) :
      Analysis.Comparison.lowerRegularization U gE z =
        Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z := by
    unfold Analysis.Comparison.lowerRegularization
    apply congrArg (fun q => iSup q)
    funext r
    apply congrArg (fun q => iInf q)
    funext y
    exact (huFinite y (r.property.2 y.property)).symm
  have hBoundedFormula :=
    Obstacle.Internal.Comparison.bounded_reduction_source p U hU A hA ψ.function hψU
  have hBalCanonical (z : GeneralReference.continuation D b) :
      PParabolic.boundedBalayage p U ψ.function A z.val = essLiminf U u z := by
    have hStarReg := hEnvelopeLsc.2.2 uStar hStarSuper.1 hStarLeReal z.val z.property
    calc
      PParabolic.boundedBalayage p U ψ.function A z.val =
          Obstacle.Internal.Comparison.compactLowerRegularization U gE z.val :=
        (hsourceEnvelope z.val z.property).symm
      _ = Analysis.Comparison.lowerRegularization U gE z.val :=
        hBoundedFormula.2.2.2.1 gE z.val z.property
      _ = Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val :=
        hRegularizationEq z.val
      _ = essLiminf U u z :=
        le_antisymm (hOrdLeCanonical z) (by
          calc
            essLiminf U u z = uStar z.val := (hStarRep z).symm
            _ ≤ Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val := hStarReg)
  have hBalEq (z : GeneralReference.continuation D b) :
      PParabolic.boundedBalayage p U ψ.function A z.val =
        GeneralReference.balayage p D b ψ z := by
    change PParabolic.boundedBalayage p U ψ.function A z.val =
      Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val
    exact PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
      p U hU A hA ψ.function hψU z.val z.property
  have hCanonicalAE : ∀ᵐ z ∂volume.restrict U, u z = uCan z := by
    filter_upwards [hCanonical.2.2, ae_restrict_mem hU.measurableSet] with z hcan hz
    have hcoe : (u z : EReal) = (uCan z : EReal) := by
      calc
        (u z : EReal) = essLiminf U u ⟨z, hz⟩ := (hcan hz).symm
        _ = PParabolic.boundedBalayage p U ψ.function A z := (hBalCanonical ⟨z, hz⟩).symm
        _ = GeneralReference.balayage p D b ψ ⟨z, hz⟩ := hBalEq ⟨z, hz⟩
        _ = (uCan z : EReal) := (hCanEq ⟨z, hz⟩).symm
    exact EReal.coe_injective hcoe
  refine ⟨A, hA, hψA, v, g, u₀, u, uCan, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hWithLimit,
    hCanonicalAE, ?_⟩
  · intro j
    exact (hvMajorant j).1.1
  · intro j z hz
    exact ⟨((hvMajorant j).1.2 z hz).1, (hvMajorant j).2 z hz,
      ((hvMajorant j).1.2 z hz).2⟩
  · intro z hz
    exact ⟨(hselection z hz).1, (hselection z hz).2.1⟩
  · intro z
    have hStarReg := hEnvelopeLsc.2.2 uStar hStarSuper.1 hStarLeReal z.val z.property
    calc
      Analysis.Comparison.lowerRegularization U gE z.val =
          Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val :=
        hRegularizationEq z.val
      _ = essLiminf U u z :=
        le_antisymm (hOrdLeCanonical z) (by
          calc
            essLiminf U u z = uStar z.val := (hStarRep z).symm
            _ ≤ Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val := hStarReg)
      _ = PParabolic.boundedBalayage p U ψ.function A z.val := (hBalCanonical z).symm
      _ = GeneralReference.balayage p D b ψ z := hBalEq z
  · intro j z hz
    exact hvFinite j z hz
  · intro z hz
    exact huFinite z hz
  · intro z
    exact hTendstoPoint z.val z.property
  · intro j
    exact hweak j
  · intro z
    exact hCanEq z


end PParabolic.Internal.TierC.BalayageProperties
