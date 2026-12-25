/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.EnergyCompetitors
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.Obstacle.Reduction.EnergyTestRegularization
import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.Obstacle.Reduction.GlobalZeroTraceProfile
import PParabolic.Capacity.Compact.OuterObstacleMass
import PParabolic.Obstacle.Reduction.OuterCompactApproximation
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Outer energy competitors and comparison with unit-height capacity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference
private theorem outer_energy_approximation_hasZeroReferenceValues_congr {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) (u v : PParabolic.Space n × ℝ → ℝ)
    (hEq : ∀ z : PParabolic.GeneralReference.continuation D b,
      v z.val = u z.val)
    (hv : PParabolic.GeneralReference.HasZeroReferenceValues p D b v) :
    PParabolic.GeneralReference.HasZeroReferenceValues p D b u := by
  classical
  let U := PParabolic.GeneralReference.continuation D b
  have hUopen : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  rcases hv with ⟨hvmeas, ⟨w, hw, hvalue⟩, hinitial⟩
  have hEqVU : v =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact hEq ⟨z, hz⟩
  have humeas : AEStronglyMeasurable u (volume.restrict U) :=
    hvmeas.congr hEqVU
  have hvalueU : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) := by
    filter_upwards [hvalue, ae_restrict_mem measurableSet_Ioi] with t ht htIoi
    filter_upwards [ht, ae_restrict_mem D.geometry.1.measurableSet] with x hx hxD
    exact hx.trans (hEq ⟨(x,t), ⟨hxD, htIoi⟩⟩)
  have hinitialEq (δ : ℝ) :
      (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
            ENNReal.ofReal ((u (x,t)) ^ 2) =
        (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
            ENNReal.ofReal ((v (x,t)) ^ 2) := by
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hpoint := hEq ⟨(x,t), ⟨hx, ht.1⟩⟩
    rw [hpoint]
  have hinitial' : Tendsto
      (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u (x,t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    apply hinitial.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hinitialEq δ).symm
  exact ⟨humeas, ⟨w, hw, hvalueU⟩, hinitial'⟩

private theorem smooth_obstacle_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψupper : ∀ z, ψ.function z ≤ 1) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ z : PParabolic.GeneralReference.continuation D b,
          (u z.val : EReal) =
            PParabolic.GeneralReference.balayage p D b ψ z) ∧
        (fun z : PParabolic.GeneralReference.continuation D b => u z.val) =
          PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ ∧
        IsWeakSupersolution p (PParabolic.GeneralReference.continuation D b) u ∧
        (∀ z : PParabolic.GeneralReference.continuation D b,
          0 ≤ u z.val ∧ u z.val ≤ 1) ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.GeneralReference.continuation D b) u G ∧
        IsRieszMeasure p (PParabolic.GeneralReference.continuation D b) u
          (PParabolic.GeneralReference.obstacleMeasure hn p hp D b ψ) ∧
        PParabolic.GeneralReference.HasZeroReferenceValues p D b u ∧
        (essSup (fun t => ∫⁻ x in D.carrier,
            ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2))
            (volume.restrict (Ioi b)) +
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
            ∂volume.restrict (D.carrier ×ˢ Ioi b) ≤ 2 *
          PParabolic.GeneralReference.obstacleMeasure hn p hp D b ψ Set.univ) := by
  classical
  let U := PParabolic.GeneralReference.continuation D b
  let K := tsupport ψ.function
  let μ : Measure U := PParabolic.GeneralReference.obstacleMeasure hn p hp D b ψ
  obtain ⟨a, ha, hψa, u, G, hu, hweak, hbound, hinitial, htrunc,
      hcoh, hidentity, hsupp, hmass, hfinite⟩ :=
    PParabolic.GeneralReference.obstacle_energy_test_regularization_fixed_data
      hn p hp D b ψ
  have hμpotential : PParabolic.GeneralReference.IsPotentialRieszMeasure p U
      (PParabolic.GeneralReference.balayage p D b ψ) μ := by
    exact (PParabolic.GeneralReference.obstacleMeasure_characterization
      hn p hp D b ψ μ).mpr rfl
  rcases hμpotential with ⟨hUopen, v₀, hv₀, hRiesz₀⟩
  have huEq (z : U) : v₀ z.val = u z.val := by
    apply EReal.coe_injective
    calc
      (v₀ z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := hv₀ z
      _ = (u z.val : EReal) := (hu z).symm
  have hRiesz := PParabolic.IsRieszMeasure.congr_on
    p U hUopen v₀ u (fun z hz => huEq ⟨z,hz⟩) μ hRiesz₀
  have hheight (z : U) : 0 ≤ u z.val ∧ u z.val ≤ 1 := by
    obtain ⟨u₁, hu₁, _, _, hnonneg, hupper, _, _, _⟩ :=
      PParabolic.GeneralReference.balayage_properties hn p hp D b ψ
    have hsame (z : U) : u z.val = u₁ z.val := by
      apply EReal.coe_injective
      calc
        (u z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := hu z
        _ = (u₁ z.val : EReal) := (hu₁ z).symm
    have hn' := hnonneg z.val z.property
    have hu' := hupper 1 hψupper z.val z.property
    rw [hsame z]
    exact ⟨hn', hu'⟩
  have hdata : PParabolic.GeneralReference.ObstacleEnergyData p D b 1 u G := by
    refine ⟨by norm_num, hweak, ?_, hcoh, hinitial, ?_⟩
    · intro z hz
      exact hheight ⟨z, hz⟩
    · intro ε hε
      obtain ⟨N, hN, hfront, hzero, _⟩ := htrunc ε hε
      refine ⟨N, hN, hfront, ?_⟩
      intro x hx hxN t ht
      have hle := le_max_left (u (x,t) - ε) 0
      rw [hzero x hx hxN t ht] at hle
      linarith
  have hsource : μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
      μ (Subtype.val ⁻¹' K) < ⊤ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z : U, φ.val z.val ∂μ := ⟨hmass, hfinite, hidentity⟩
  have hregularized := PParabolic.GeneralReference.obstacle_energy_test_regularization_of_data
    p D b 1 u G μ K hdata hsource
  have hselftest : ∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
      ∃ C : Set (PParabolic.Space n × ℝ),
        ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
          IsCompact C ∧ C ⊆ U ∧ (∀ j, tsupport (φ j).val ⊆ C) ∧
          (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ 1) ∧
          (∀ j, (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) =
              ∫ z : U, (φ j).val z.val ∂μ ∧
            0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
            (∫ z : U, (φ j).val z.val ∂μ) ≤ (μ Set.univ).toReal) ∧
          Tendsto (fun j => ∫ z in U,
            Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
            atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
    intro ε hε
    filter_upwards [hregularized ε hε] with T hT
    obtain ⟨C, φ, hC, hCU, hsuppφ, hcapφ, hpair, _hgrad, hlim⟩ := hT
    refine ⟨C, φ, hC, hCU, hsuppφ, hcapφ, ?_, hlim⟩
    intro j
    constructor
    · calc
        _ = ∫ z : U, (φ j).val z.val ∂μ := (hidentity (φ j)).2
        _ = _ := rfl
    · refine ⟨(hpair j).1, ?_⟩
      calc
        _ ≤ (μ (Subtype.val ⁻¹' K)).toReal := by
          simpa only [one_mul] using (hpair j).2
        _ = (μ Set.univ).toReal :=
          congrArg ENNReal.toReal hmass.symm
  have hterm : ∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
      PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ≤ (μ Set.univ).toReal := by
    intro ε hε
    filter_upwards [hselftest ε hε] with T hT
    obtain ⟨C, φ, hC, hCU, hsuppφ, hcapφ, hpair, hlim⟩ := hT
    have hpairBound (j : ℕ) :
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) ≤
          (μ Set.univ).toReal := by
      calc
        _ = ∫ z : U, (φ j).val z.val ∂μ := (hpair j).1
        _ ≤ (μ Set.univ).toReal := (hpair j).2.2
    exact isClosed_Iic.mem_of_tendsto hlim (Eventually.of_forall hpairBound)
  have hnonneg (z : U) : 0 ≤ u z.val := (hheight z).1
  have hsmu : AEStronglyMeasurable u (volume.restrict U) := hweak.1.1
  have hcollar : ∀ ε : ℝ, 0 < ε →
      ∃ N : Set (PParabolic.Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
        ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → max (u (x,t) - ε) 0 = 0 := by
    intro ε hε
    obtain ⟨N, hN, hfront, hzero, _⟩ := htrunc ε hε
    exact ⟨N, hN, hfront, hzero⟩
  obtain ⟨hgradInt, hgradBound, _hzeroGrad⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_global_energy p D b
      (μ Set.univ).toReal u G ENNReal.toReal_nonneg hnonneg hinitial hcollar
      hsmu hcoh hterm
  obtain ⟨u₀, hu₀, hzero₀⟩ :=
    PParabolic.GeneralReference.obstacle_global_zero_profile hn p hp D b ψ
  have huZeroEq (z : U) : u₀ z.val = u z.val := by
    apply EReal.coe_injective
    calc
      (u₀ z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := hu₀ z
      _ = (u z.val : EReal) := (hu z).symm
  have hzero := outer_energy_approximation_hasZeroReferenceValues_congr p D b u u₀
    huZeroEq hzero₀
  have hprod :
      (volume.restrict D.carrier).prod (volume.restrict (Ioi b)) =
        volume.restrict (D.carrier ×ˢ Ioi b) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsect : ∀ᵐ t ∂volume.restrict (Ioi b),
      AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict D.carrier) := by
    have hsmu' : AEStronglyMeasurable u
        ((volume.restrict D.carrier).prod (volume.restrict (Ioi b))) := by
      rw [hprod]
      simpa [U, PParabolic.GeneralReference.continuation] using hsmu
    exact hsmu'.prodMk_right
  let ε : ℕ → ℝ := (fun r : ℝ => r⁻¹) ∘
    (Nat.cast : ℕ → ℝ) ∘ (fun j : ℕ => j + 1)
  have hεpos (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htermAll : ∀ᵐ t ∂volume.restrict (Ioi b),
      ∀ j, PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b (ε j) t u G ≤ (μ Set.univ).toReal := by
    apply ae_all_iff.mpr
    intro j
    exact hterm (ε j) (hεpos j)
  have hEndpointAE : ∀ᵐ t ∂volume.restrict (Ioi b),
      (∫ x in D.carrier, (1 / 2 : ℝ) * u (x,t) ^ 2) ≤ (μ Set.univ).toReal := by
    filter_upwards [htermAll, hsect, ae_restrict_mem measurableSet_Ioi]
      with t hterms htMeas htIoi
    let f : ℕ → PParabolic.Space n → ℝ := fun j x =>
      (1 / 2 : ℝ) * max (u (x,t) - ε j) 0 ^ 2
    have hFI : ∀ j, AEStronglyMeasurable (f j) (volume.restrict D.carrier) := by
      intro j
      have hcont : Continuous (fun r : ℝ =>
          (1 / 2 : ℝ) * max (r - ε j) 0 ^ 2) := by fun_prop
      exact hcont.comp_aestronglyMeasurable htMeas
    have hboundF : ∀ j, ∀ᵐ x ∂volume.restrict D.carrier, ‖f j x‖ ≤ 1 / 2 := by
      intro j
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hux := hheight ⟨(x,t), ⟨hx, htIoi⟩⟩
      dsimp [f]
      have hmax0 : 0 ≤ max (u (x,t) - ε j) 0 := le_max_right _ _
      have hmax1 : max (u (x,t) - ε j) 0 ≤ 1 :=
        max_le (by linarith [hux.2, (hεpos j).le]) (by norm_num)
      have hnonnegF : 0 ≤ (1 / 2 : ℝ) * max (u (x,t) - ε j) 0 ^ 2 := by positivity
      rw [abs_of_nonneg hnonnegF]
      nlinarith [sq_nonneg (max (u (x,t) - ε j) 0)]
    have hconstInt : Integrable (fun _ : PParabolic.Space n => (1 / 2 : ℝ))
        (volume.restrict D.carrier) := by
      have hfinite : (volume.restrict D.carrier) Set.univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        simpa using D.geometry.2.2.1.measure_lt_top
      exact (integrable_const_iff).2 (Or.inr ⟨hfinite⟩)
    have hfunlim : ∀ᵐ x ∂volume.restrict D.carrier,
        Tendsto (fun j => f j x) atTop (𝓝 ((1 / 2 : ℝ) * u (x,t) ^ 2)) := by
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hux := hheight ⟨(x,t), ⟨hx, htIoi⟩⟩
      have hcont : Continuous (fun r : ℝ =>
          (1 / 2 : ℝ) * max (u (x,t) - r) 0 ^ 2) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp hεt
      change Tendsto (fun j => (1 / 2 : ℝ) * max (u (x,t) - ε j) 0 ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * u (x,t) ^ 2))
      have hseq : Tendsto (fun j => (1 / 2 : ℝ) * max (u (x,t) - ε j) 0 ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * max (u (x,t) - 0) 0 ^ 2)) := by
        apply hlim.congr'
        filter_upwards [] with j
        rfl
      simpa [sub_zero, max_eq_left hux.1] using hseq
    have hDCT := tendsto_integral_of_dominated_convergence (fun _ => (1 / 2 : ℝ))
      hFI hconstInt hboundF hfunlim
    have hFnBound : ∀ j, (∫ x in D.carrier, f j x) ≤ (μ Set.univ).toReal := by
      intro j
      have hT := hterms j
      unfold PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy at hT
      have hgradNonneg : 0 ≤ ∫ z in D.carrier ×ˢ Ioo b t,
          (if ε j < u z then ‖G z‖ ^ p.val else 0) := by
        apply setIntegral_nonneg (D.geometry.1.measurableSet.prod measurableSet_Ioo)
        intro z hz
        split_ifs with h
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · positivity
      have hfirst : (1 / 2 : ℝ) *
          ∫ x, max (u (x,t) - ε j) 0 ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier ≤ (μ Set.univ).toReal := by
        linarith
      simpa [f, PParabolic.FunctionSpaces.spatialMeasure, integral_const_mul] using hfirst
    have hlimBound := isClosed_Iic.mem_of_tendsto hDCT (Eventually.of_forall hFnBound)
    simpa only [Set.mem_Iic] using hlimBound
  have hμfinite : μ Set.univ < ⊤ := by
    rw [hmass]
    exact hfinite
  have hgradENN :
      (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U) ≤ μ Set.univ := by
    have hnonnegPow : ∀ᵐ z ∂volume.restrict U, 0 ≤ ‖G z‖ ^ p.val :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← ofReal_integral_eq_lintegral_ofReal hgradInt hnonnegPow]
    calc
      ENNReal.ofReal (∫ z in U, ‖G z‖ ^ p.val) ≤
          ENNReal.ofReal ((μ Set.univ).toReal) := ENNReal.ofReal_le_ofReal hgradBound
      _ = μ Set.univ := ENNReal.ofReal_toReal (ne_of_lt hμfinite)
  have hL2ENN : essSup (fun t => ∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2))
      (volume.restrict (Ioi b)) ≤ μ Set.univ := by
    have hbounded : IsCoboundedUnder (· ≤ ·)
        (ae (volume.restrict (Ioi b)))
        (fun t => ∫⁻ x in D.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2)) :=
      ⟨0, fun _ _ => bot_le⟩
    have hhalfInt : Integrable (fun _ : PParabolic.Space n => (1 / 2 : ℝ))
        (volume.restrict D.carrier) := by
      have hfinite : (volume.restrict D.carrier) Set.univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        simpa using D.geometry.2.2.1.measure_lt_top
      exact (integrable_const_iff).2 (Or.inr ⟨hfinite⟩)
    have hAE : ∀ᵐ t ∂volume.restrict (Ioi b),
        (∫⁻ x in D.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2)) ≤ μ Set.univ := by
      filter_upwards [hEndpointAE, hsect, ae_restrict_mem measurableSet_Ioi]
        with t hT htMeas htIoi
      have hfint : Integrable (fun x => (1 / 2 : ℝ) * u (x,t) ^ 2)
          (volume.restrict D.carrier) := by
        have hmeas : AEStronglyMeasurable
            (fun x => (1 / 2 : ℝ) * u (x,t) ^ 2)
            (volume.restrict D.carrier) := by
          have hcont : Continuous (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2) := by fun_prop
          exact hcont.comp_aestronglyMeasurable htMeas
        have hbound : ∀ᵐ x ∂volume.restrict D.carrier,
            ‖(1 / 2 : ℝ) * u (x,t) ^ 2‖ ≤ 1 / 2 := by
          filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
          have hu' := hheight ⟨(x,t), ⟨hx, htIoi⟩⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [hu'.2, hu'.1]
        exact hhalfInt.mono' hmeas hbound
      have hnonneg : ∀ᵐ x ∂volume.restrict D.carrier,
          0 ≤ (1 / 2 : ℝ) * u (x,t) ^ 2 := Eventually.of_forall fun _ => by positivity
      have hlin := ofReal_integral_eq_lintegral_ofReal hfint hnonneg
      have hreal := ENNReal.ofReal_le_ofReal hT
      rw [hlin] at hreal
      exact hreal.trans (ENNReal.ofReal_toReal (ne_of_lt hμfinite)).le
    exact essSup_le_of_ae_le (μ Set.univ) hAE hbounded
  have henergy : essSup (fun t => ∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2))
      (volume.restrict (Ioi b)) +
      ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U ≤ 2 * μ Set.univ := by
    calc
      _ ≤ μ Set.univ + μ Set.univ := add_le_add hL2ENN hgradENN
      _ = 2 * μ Set.univ := by simp [two_mul]
  have hpotential : (fun z : U => u z.val) =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ := by
    exact (PParabolic.GeneralReference.obstaclePotential_characterization
      hn p hp D b ψ (fun z => u z.val)).mp hu
  exact ⟨u, G, hu, hpotential, hweak, hheight, hcoh, hRiesz, hzero, henergy⟩

private theorem degenerate_obstacle_handoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (hp2 : 2 < p.val) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψupper : ∀ z, ψ.function z ≤ 1) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation D b,
        ψ.function z.val ≤ U z.val) ∧
      (∀ z : PParabolic.GeneralReference.continuation D b,
        0 ≤ U z.val ∧ U z.val ≤ 1) ∧
      (fun z : PParabolic.GeneralReference.continuation D b => U z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p hpW D b ψ ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp w p.q (volume.restrict (Ioi b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            fun x => U (x,t))) := by
  classical
  obtain ⟨u, hbal, -, -, hnn, hle, hzero, -, -⟩ :=
    PParabolic.GeneralReference.balayage_properties hn p hpW D b ψ
  have hopen : IsOpen (PParabolic.GeneralReference.continuation D b) :=
    D.geometry.1.prod isOpen_Ioi
  have henv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope _ hopen
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p
      (PParabolic.GeneralReference.continuation D b) ψ.function)
  have hcontact : ∀ z : PParabolic.GeneralReference.continuation D b,
      ψ.function z.val ≤ u z.val := by
    intro z
    have h1 : ((ψ.function z.val : ℝ) : EReal) ≤
        PParabolic.GeneralReference.balayage p D b ψ z := by
      have := henv.2.2 (fun y => (ψ.function y : EReal))
        ((continuous_coe_real_ereal.comp hψcont).lowerSemicontinuous.lowerSemicontinuousOn _)
        (fun y hy => by
          unfold PParabolic.Supersolutions.Comparison.pointwiseReduction
          exact le_iInf fun v => (v.property.2 y hy).2) z.val z.property
      simpa [PParabolic.GeneralReference.balayage] using this
    rw [← hbal z] at h1
    exact_mod_cast h1
  refine ⟨u, hcontact, fun z => ⟨hnn z.val z.property, hle 1 hψupper z.val z.property⟩, ?_, ?_⟩
  · exact (PParabolic.GeneralReference.obstaclePotential_characterization hn p hpW D b ψ
      (fun z => u z.val)).mp hbal
  · obtain ⟨-, ⟨w, hw, hwv⟩, -⟩ := hzero
    exact ⟨w, hw, hwv⟩

private theorem continuous_of_balayage {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b) (hψ : Continuous ψ.function)
    (hcap : ∀ z, ψ.function z ≤ 1) (u : Space n × ℝ → ℝ)
    (hu : ∀ z : PParabolic.GeneralReference.continuation D b,
      (u z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) :
    ContinuousOn u (PParabolic.GeneralReference.continuation D b) := by
  obtain ⟨B, hB⟩ := ψ.compactSupport.bddAbove_image continuous_snd.continuousOn
  let T := max (b + 1) (B + 1)
  have hbT : b < T := (by linarith : b < b + 1).trans_le (le_max_left _ _)
  let Q : PParabolic.GeneralReference.ReferenceCylinder n := ⟨D, b, T, hbT⟩
  have hs : tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q := by
    intro z hz
    have hzU := ψ.support_subset hz
    have hzt : z.2 ≤ B := hB ⟨z, hz, rfl⟩
    exact ⟨hzU.1, hzU.2, (by linarith : z.2 < B + 1).trans_le (le_max_right _ _)⟩
  obtain ⟨_, _, _, _, v, _, _, _, _, hFamily⟩ :=
    PParabolic.GeneralReference.exists_penalty_family_degenerate hn p hp2 Q 1
      (by norm_num) ψ hψ hs hcap
  have hv : ContinuousOn v (closure D.carrier ×ˢ Ici b) :=
    hFamily.2.2.2.2.2.2.2.1
  have hvOn : ContinuousOn v (PParabolic.GeneralReference.continuation D b) :=
    hv.mono (fun z hz => ⟨subset_closure hz.1, show b ≤ z.2 from le_of_lt hz.2⟩)
  apply hvOn.congr
  intro z hz
  apply EReal.coe_injective
  exact (hu ⟨z, hz⟩).trans (hFamily.2.2.2.2.2.2.2.2.2.1 z hz).symm

/-- One fixed smooth outer-obstacle family supplies the exact witnesses. The degenerate penalty-family result gives continuity of each balayage potential. The lower-semicontinuous envelope of the pointwise reduction gives pointwise obstacle majorization. A test with the continuous potentials themselves bounds the energy of the continuous real potentials. -/
theorem exists_outer_energy_competitors {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp2 : 2 < p.val) (d : PParabolic.GeneralReference.CapacityDatum n) :
    let d₁ : PParabolic.GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let U := PParabolic.GeneralReference.continuation d₁.domain d₁.bottom
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (N : Set (PParabolic.Space n × ℝ))
      (ψD : ℕ → PParabolic.GeneralReference.ObstacleDatum d₁.domain d₁.bottom)
      (u : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μ : ℕ → Measure U),
      IsCompact N ∧ N ⊆ U ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ N ∧
        d₁.compactSet ⊆ interior {z | ψ j z = 1} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ 1) ∧
      (∀ j, d₁.compactSet ⊆ tsupport (ψ j)) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ j, tsupport (ψ (j + 1)) ⊆ tsupport (ψ j)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d₁.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop
        (𝓝 (Set.indicator d₁.compactSet (fun _ => (1 : ℝ)) z))) ∧
      (∀ j z, (ψD j).function z = ψ j z) ∧
      (∀ j, μ j = PParabolic.GeneralReference.obstacleMeasure hn p hp
        d₁.domain d₁.bottom (ψD j)) ∧
      (∀ j, (fun z : U => u j z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p hp
          d₁.domain d₁.bottom (ψD j)) ∧
      (∀ j, PParabolic.GeneralReference.IsPotentialRieszMeasure p U
        (PParabolic.GeneralReference.balayage p d₁.domain d₁.bottom (ψD j)) (μ j)) ∧
      (∀ j, IsRieszMeasure p U (u j) (μ j)) ∧
      (∀ (j : ℕ) (z : U), (u j z.val : EReal) =
        PParabolic.GeneralReference.balayage p d₁.domain d₁.bottom (ψD j) z) ∧
      (∀ (j : ℕ) (z : U), (ψD j).function z.val ≤ u j z.val) ∧
      (∀ (j : ℕ) (z : U), 0 ≤ u j z.val ∧ u j z.val ≤ 1) ∧
      (∀ j, PParabolic.GeneralReference.HasZeroReferenceValues p d₁.domain d₁.bottom (u j)) ∧
      (∀ j, ContinuousOn (u j) U) ∧
      (∀ j, IsWeakSupersolution p U (u j)) ∧
      (∀ j, Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j)) ∧
      (∀ j, essSup (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u j (x,t) ^ 2))
          (volume.restrict (Ioi d₁.bottom)) +
        ∫⁻ z, ENNReal.ofReal (‖G j z‖ ^ p.val) ∂volume.restrict U ≤
          2 * μ j Set.univ) ∧
      (∀ j z, z ∈ d₁.compactSet → 1 ≤ u j z) := by
  classical
  dsimp only
  let d₁ : PParabolic.GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let U : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation d₁.domain d₁.bottom
  obtain ⟨ψ, N, hN, hNU, hψprops, hψK, hψanti, hψnested,
      hψnear, hψlimit⟩ :=
    PParabolic.GeneralReference.exists_smooth_outer_obstacles hn p hp d₁
  let ψD : ℕ → PParabolic.GeneralReference.ObstacleDatum d₁.domain d₁.bottom :=
    fun j => {
      function := ψ j
      nonneg := fun z => ((hψprops j).2.2.2.2 z).1
      bounded := ⟨1, by
        rintro y ⟨z, rfl⟩
        exact ((hψprops j).2.2.2.2 z).2⟩
      compactSupport := (hψprops j).2.1
      support_subset := ((hψprops j).2.2.1).trans hNU }
  have hψcont (j : ℕ) : Continuous (ψD j).function := (hψprops j).1.continuous
  have hψupper (j : ℕ) (z : PParabolic.Space n × ℝ) : (ψD j).function z ≤ 1 :=
    ((hψprops j).2.2.2.2 z).2
  have hExists (j : ℕ) : ∃ u G,
      (∀ z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom,
        (u z.val : EReal) = PParabolic.GeneralReference.balayage p
          d₁.domain d₁.bottom (ψD j) z) ∧
      (fun z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom => u z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p hp
          d₁.domain d₁.bottom (ψD j) ∧
      IsWeakSupersolution p U u ∧
      (∀ z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom,
        0 ≤ u z.val ∧ u z.val ≤ 1) ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      IsRieszMeasure p U u
        (PParabolic.GeneralReference.obstacleMeasure hn p hp
          d₁.domain d₁.bottom (ψD j)) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p d₁.domain d₁.bottom u ∧
      (essSup (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2))
          (volume.restrict (Ioi d₁.bottom)) +
        ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U ≤
          2 * PParabolic.GeneralReference.obstacleMeasure hn p hp
            d₁.domain d₁.bottom (ψD j) Set.univ) := by
    exact smooth_obstacle_energy hn p hp d₁.domain d₁.bottom
      (ψD j) (hψupper j)
  choose u G hu hpotential hweak hbounds hcoh hRiesz hzero henergy using hExists
  let μ : ℕ → Measure U := fun j =>
    PParabolic.GeneralReference.obstacleMeasure hn p hp d₁.domain d₁.bottom (ψD j)
  have hμrecipe (j : ℕ) : μ j =
      PParabolic.GeneralReference.obstacleMeasure hn p hp d₁.domain d₁.bottom (ψD j) := rfl
  have hμpotential (j : ℕ) : PParabolic.GeneralReference.IsPotentialRieszMeasure p U
      (PParabolic.GeneralReference.balayage p d₁.domain d₁.bottom (ψD j)) (μ j) := by
    exact (PParabolic.GeneralReference.obstacleMeasure_characterization
      hn p hp d₁.domain d₁.bottom (ψD j) (μ j)).mpr (hμrecipe j)
  have hC4Exists (j : ℕ) : ∃ V : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom,
        (ψD j).function z.val ≤ V z.val) ∧
      (∀ z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom,
        0 ≤ V z.val ∧ V z.val ≤ 1) ∧
      (fun z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom => V z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p hp
          d₁.domain d₁.bottom (ψD j) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p d₁.domain.geometry.1,
        MemLp w p.q (volume.restrict (Ioi d₁.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d₁.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure d₁.domain.carrier]
            fun x => V (x,t))) := by
    exact degenerate_obstacle_handoff hn p hp hp2 d₁.domain d₁.bottom
      (ψD j) (hψcont j) (hψupper j)
  choose V hcontact hVbounds hVpotential hVprofile using hC4Exists
  have hsame (j : ℕ) (z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom) :
      u j z.val = V j z.val := by
    calc
      u j z.val = PParabolic.GeneralReference.obstaclePotential hn p hp
          d₁.domain d₁.bottom (ψD j) z := congrFun (hpotential j) z
      _ = V j z.val := (congrFun (hVpotential j) z).symm
  have hmajor (j : ℕ) (z : PParabolic.GeneralReference.continuation d₁.domain d₁.bottom) :
      (ψD j).function z.val ≤ u j z.val := by
    rw [hsame]
    exact hcontact j z
  have hupperK (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ d₁.compactSet) : 1 ≤ u j z := by
    have hψeq : (ψD j).function z = 1 := by
      have hh := interior_subset ((hψprops j).2.2.2.1 hz)
      simpa [d₁] using hh
    have hzU : z ∈ U := by
      have hzD := d₁.subset hz
      exact ⟨hzD.1, hzD.2.1⟩
    have hU := hmajor j ⟨z, hzU⟩
    rw [hψeq] at hU
    exact hU
  have hcontinuous (j : ℕ) : ContinuousOn (u j) U :=
    continuous_of_balayage hn p hp2 d₁.domain d₁.bottom (ψD j)
      (hψcont j) (hψupper j) (u j) (hu j)
  refine ⟨ψ, N, ψD, u, G, μ, hN, hNU, ?_, hψK, hψanti, hψnested,
    hψnear, ?_, ?_, ?_, ?_, hμpotential, hRiesz, hu, hmajor,
    hbounds, hzero, hcontinuous, hweak, hcoh, ?_, hupperK⟩
  · intro j
    rcases hψprops j with ⟨hsmooth, hcompact, hsupp, hplateau, hrange⟩
    refine ⟨hsmooth, hcompact, hsupp, ?_, hrange⟩
    simpa [d₁] using hplateau
  · intro z
    simpa [d₁] using hψlimit z
  · intro j z
    rfl
  · exact hμrecipe
  · intro j
    exact hpotential j
  · intro j
    exact henergy j

/-- A real-valued superparabolic function remains superparabolic on every
subset of its domain. -/
theorem superparabolic_real_restrict {n : ℕ} {p : Exponent}
    {U V : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    (hVU : V ⊆ U)
    (hu : IsSuperparabolic p U (fun z => (u z : EReal))) :
    IsSuperparabolic p V (fun z => (u z : EReal)) := by
  refine ⟨hu.1.mono hVU, ?_, ?_, ?_⟩
  · intro z hz
    exact hu.2.1 z (hVU hz)
  · intro z hz
    apply subset_closure
    exact ⟨hz, EReal.coe_ne_top _⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    apply hu.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem energyCost_le_continuation {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    energyCost p d u G ≤
      essSup (fun t => ∫⁻ x in d.domain.carrier,
        ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
        (volume.restrict (Ioi d.bottom)) +
      ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
        ∂volume.restrict (GeneralReference.continuation d.domain d.bottom) := by
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  let Q := d.domain.carrier ×ˢ Ioo d.bottom d.top
  let ftime : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in d.domain.carrier,
    ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2)
  have htimeSub : Ioo d.bottom d.top ⊆ Ioi d.bottom := by
    intro t ht
    exact ht.1
  have htimeMeasure : volume.restrict (Ioo d.bottom d.top) ≤
      volume.restrict (Ioi d.bottom) := Measure.restrict_mono htimeSub le_rfl
  have htimeWindowBound : IsCoboundedUnder (· ≤ ·)
      (ae (volume.restrict (Ioo d.bottom d.top))) ftime :=
    ⟨0, fun _ _ => bot_le⟩
  have htimeRayBound : IsCoboundedUnder (· ≤ ·)
      (ae (volume.restrict (Ioi d.bottom))) ftime :=
    ⟨0, fun _ _ => bot_le⟩
  have htimeRayTop : IsBoundedUnder (· ≤ ·)
      (ae (volume.restrict (Ioi d.bottom))) ftime :=
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  have hess : essSup ftime (volume.restrict (Ioo d.bottom d.top)) ≤
      essSup ftime (volume.restrict (Ioi d.bottom)) :=
    essSup_mono_measure' htimeMeasure htimeWindowBound htimeRayTop
  have hQsub : Q ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, hbt, _⟩
    exact ⟨hx, hbt⟩
  have hQmeasure : volume.restrict Q ≤ volume.restrict U :=
    Measure.restrict_mono hQsub le_rfl
  have hgrad : (∫⁻ z in Q, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤
      ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U :=
    lintegral_mono' hQmeasure fun _ => le_rfl
  dsimp [energyCost, Q, U, ftime]
  exact add_le_add hess hgrad

/-- For the same smooth
outer-obstacle family used to construct genuine energy competitors, the energy
capacity of the unit-height compact datum is at most twice its measure
capacity. The limit uses the total masses of those exact obstacle measures,
including when the limiting capacity is zero. -/
theorem energyCapacity_le_parabolicCapacity_unitHeight {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp2 : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) :
    let d₁ : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    energyCapacity p d₁ ≤
      (2 : ℝ≥0∞) * GeneralReference.parabolicCapacity hn p hp d₁ := by
  classical
  dsimp only
  let d₁ : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  obtain ⟨ψ, N, ψD, u, G, μ, hN, hNU, hψprops, hψK, hψanti, hψnested,
      hψnear, hψlimit, hψDfun, hμeq, hpotential, hμpotential, hRiesz, hreal,
      hmajor, hbounds, hzero, hcontinuous, hweak, hcoh, henergy, hupperK⟩ :=
    PParabolic.GeneralReference.exists_outer_energy_competitors hn p hp hp2 d
  have hψdatum : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψD j).function ∧
      HasCompactSupport (ψD j).function ∧ tsupport (ψD j).function ⊆ N ∧
      d₁.compactSet ⊆ interior {z | (ψD j).function z = d₁.height} ∧
      ∀ z, 0 ≤ (ψD j).function z ∧ (ψD j).function z ≤ d₁.height := by
    intro j
    have hψfun : (ψD j).function = ψ j := funext (hψDfun j)
    constructor
    · simpa only [hψfun] using (hψprops j).1
    constructor
    · simpa only [hψfun] using (hψprops j).2.1
    constructor
    · simpa only [hψfun] using (hψprops j).2.2.1
    constructor
    · simpa [d₁, hψfun] using (hψprops j).2.2.2.1
    · simpa [d₁, hψfun] using (hψprops j).2.2.2.2
  have hψK' : ∀ j, d₁.compactSet ⊆ tsupport (ψD j).function := by
    intro j z hz
    have hψfun : (ψD j).function = ψ j := funext (hψDfun j)
    simpa only [hψfun] using hψK j hz
  have hψanti' : ∀ z, Antitone (fun j => (ψD j).function z) := by
    intro z i j hij
    change (ψD j).function z ≤ (ψD i).function z
    rw [hψDfun i z, hψDfun j z]
    exact hψanti z hij
  have hψnear' : ∀ V : Set (Space n × ℝ), IsOpen V → d₁.compactSet ⊆ V →
      ∀ᶠ j in atTop, tsupport (ψD j).function ⊆ V := by
    intro V hV hKV
    filter_upwards [hψnear V hV hKV] with j hj
    have hψfun : (ψD j).function = ψ j := funext (hψDfun j)
    simpa only [hψfun] using hj
  obtain ⟨χ, _, _, _, _, _, hfiniteSeq, _, hmassLimit, hcapacityMass⟩ :=
    PParabolic.GeneralReference.tendsto_obstacleMeasure_mass_of_outer_approximation hn p hp d₁ ψD N
      hN hNU hψdatum hψK' hψanti' hψnear'
  have hmassLimit' : Tendsto (fun j => μ j Set.univ) atTop
      (𝓝 (GeneralReference.parabolicCapacity hn p hp d₁)) := by
    have hmassEq : ∀ j, μ j Set.univ =
        (GeneralReference.obstacleMeasure hn p hp d₁.domain d₁.bottom (ψD j)) Set.univ :=
      fun j => congrArg (fun ν : Measure (GeneralReference.continuation d₁.domain d₁.bottom) =>
        ν Set.univ) (hμeq j)
    have hmass' := Tendsto.congr'
      (Eventually.of_forall fun j => (hmassEq j).symm) hmassLimit
    simpa only [hcapacityMass] using hmass'
  have hcompetitor : ∀ j, IsEnergyCompetitor p d₁ (u j) (G j) := by
    intro j
    let Q := GeneralReference.cylinder d₁.toReferenceCylinder
    have hQU : Q ⊆ GeneralReference.continuation d₁.domain d₁.bottom := by
      change d₁.domain.carrier ×ˢ Ioo d₁.bottom d₁.top ⊆
        d₁.domain.carrier ×ˢ Ioi d₁.bottom
      exact Set.prod_mono subset_rfl (fun _ ht => ht.1)
    have hrepr : ∀ z : GeneralReference.continuation d₁.domain d₁.bottom,
        (u j z.val : EReal) =
          GeneralReference.balayage p d₁.domain d₁.bottom (ψD j) z := hreal j
    obtain ⟨v, hv, hsuper, _, _, _, _, _, _⟩ :=
      PParabolic.GeneralReference.balayage_properties hn p hp d₁.domain d₁.bottom (ψD j)
    have hEq : ∀ z : GeneralReference.continuation d₁.domain d₁.bottom,
        v z.val = u j z.val := by
      intro z
      apply EReal.coe_injective
      calc
        (v z.val : EReal) =
            GeneralReference.balayage p d₁.domain d₁.bottom (ψD j) z := hv z
        _ = (u j z.val : EReal) := (hrepr z).symm
    have hsuper' : IsSuperparabolic p
        (GeneralReference.continuation d₁.domain d₁.bottom)
        (fun z => (u j z : EReal)) := by
      apply PParabolic.IsSuperparabolic.congr_on hsuper
      intro z hz
      exact congrArg (fun r : ℝ => (r : EReal)) (hEq ⟨z, hz⟩)
    have hsuperQ : IsSuperparabolic p Q (fun z => (u j z : EReal)) :=
      superparabolic_real_restrict hQU hsuper'
    have hnonneg' : ∀ z : Q,
        0 ≤ u j z.val := fun z => (hbounds j ⟨z.val, hQU z.property⟩).1
    have hcontact : ∀ z : Q,
        Set.indicator d₁.compactSet (fun _ => (1 : ℝ)) z.val ≤ u j z.val := by
      intro z
      by_cases hz : z.val ∈ d₁.compactSet
      · rw [Set.indicator_of_mem hz]
        exact hupperK j z.val hz
      · rw [Set.indicator_of_notMem hz]
        exact hnonneg' z
    have hmassFinite (j : ℕ) : μ j Set.univ < ⊤ := by
      rw [hμeq j]
      exact hfiniteSeq j
    have hcost j : energyCost p d₁ (u j) (G j) ≤
        (2 : ℝ≥0∞) * μ j Set.univ := by
      exact (energyCost_le_continuation p d₁ (u j) (G j)).trans (henergy j)
    have hcostFinite : energyCost p d₁ (u j) (G j) < ⊤ := by
      exact lt_of_le_of_lt (hcost j) (ENNReal.mul_lt_top (by norm_num) (hmassFinite j))
    have hzero' : HasZeroReferenceValuesOnCylinder p d₁ (u j) := by
      rcases hzero j with ⟨huMeas, ⟨w, hwLp, hwAe⟩, hbottom⟩
      let w' : ℝ → Sobolev p d₁.domain.geometry.1 := fun t =>
        FunctionSpaces.ZeroTraceClass.toSobolev p d₁.domain.geometry.1 (w t)
      refine ⟨huMeas.mono_measure (Measure.restrict_mono hQU le_rfl),
        ⟨w',
          (FunctionSpaces.ZeroTraceClass.toSobolev p d₁.domain.geometry.1).toContinuousLinearMap
            |>.comp_memLp' (hwLp.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)),
          ?_, ?_⟩,
        hbottom⟩
      · filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet),
          ae_restrict_mem (isOpen_Ioo.measurableSet)] with t ht _
        change (FunctionSpaces.ZeroTraceClass.toSobolev p d₁.domain.geometry.1 (w t)).val ∈
          FunctionSpaces.zeroTraceGraph p d₁.domain.geometry.1
        exact (w t).property
      · exact ae_mono (Measure.restrict_mono_set volume Ioo_subset_Ioi_self) hwAe
    have hcoh' : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u j) (G j) := by
      refine ⟨(hcoh j).1.mono_measure (Measure.restrict_mono hQU le_rfl), ?_⟩
      intro D hD a c hac hc hcl
      exact (hcoh j).2 D hD a c hac hc (hcl.trans hQU)
    exact ⟨hsuperQ, hzero', hcoh', hnonneg', hcontact, hcostFinite⟩
  have hcapacityLe : ∀ j,
      energyCapacity p d₁ ≤ energyCost p d₁ (u j) (G j) := by
    intro j
    apply sInf_le
    exact ⟨(u j, G j), hcompetitor j, rfl⟩
  have hbound : ∀ j, energyCapacity p d₁ ≤
      (2 : ℝ≥0∞) * μ j Set.univ := by
    intro j
    exact (hcapacityLe j).trans (by
      exact (energyCost_le_continuation p d₁ (u j) (G j)).trans (henergy j))
  have hscaled : Tendsto (fun j => (2 : ℝ≥0∞) * μ j Set.univ) atTop
      (𝓝 ((2 : ℝ≥0∞) * GeneralReference.parabolicCapacity hn p hp d₁)) :=
    ENNReal.Tendsto.const_mul hmassLimit' (Or.inr (by simp))
  exact isClosed_Ici.mem_of_tendsto hscaled (Eventually.of_forall hbound)

end PParabolic.GeneralReference

end
