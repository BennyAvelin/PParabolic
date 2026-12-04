/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation

import PParabolic.Obstacle.Reduction.EnergyTestRegularization
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.ObstacleMeasure
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization

/-! Unit-height continuation-potential energy controlled by its canonical mass. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

/-- For the unit-height compact capacitary potential, the global gradient
energy is bounded by the canonical continuation mass. The global and
finite-horizon bounds for the sum of the slice and gradient energies use twice
that mass. -/
theorem continuationPotential_energy_le_mul_mass_unitHeight {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n) :
    let d₁ : GeneralReference.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let U := GeneralReference.continuation d₁.domain d₁.bottom
    ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n,
      (∀ z : GeneralReference.cylinder d₁.toReferenceCylinder,
        u z.val = GeneralReference.capacitaryPotential hn p hp d₁ z) ∧
      (∀ z : U,
        u z.val = GeneralReference.continuationPotential hn p hp d₁ z) ∧
      IsWeakSupersolution p U u ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z : U, φ.val z.val ∂GeneralReference.continuationMeasure hn p hp d₁) ∧
      (GeneralReference.continuationMeasure hn p hp d₁).support ⊆
        {z : U | z.val ∈ d₁.compactSet} ∧
      (∀ ε : ℝ, 0 < ε →
        ∀ᵐ T ∂volume.restrict (Ioi d₁.bottom),
          ∃ C : Set (Space n × ℝ), ∃ φ : ℕ → Analysis.smoothTestSubmodule U,
            IsCompact C ∧ C ⊆ U ∧
            (∀ j, tsupport (φ j).val ⊆ C) ∧
            (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ 1) ∧
            (∀ j,
              ((∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) =
                (∫ z : U, (φ j).val z.val ∂GeneralReference.continuationMeasure hn p hp d₁)) ∧
              (0 ≤ ∫ z : U, (φ j).val z.val ∂GeneralReference.continuationMeasure hn p hp d₁) ∧
              ((∫ z : U, (φ j).val z.val ∂GeneralReference.continuationMeasure hn p hp d₁) ≤
                (GeneralReference.continuationMeasure hn p hp d₁ Set.univ).toReal)) ∧
            Tendsto (fun j =>
              ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
              atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p d₁.domain d₁.bottom ε T u G))) ∧
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict U) ∧
      (∫ z in U, ‖G z‖ ^ p.val) ≤
        (GeneralReference.continuationMeasure hn p hp d₁ Set.univ).toReal ∧
      (essSup (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
          (volume.restrict (Ioi d₁.bottom)) +
        ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U) ≤
        2 * GeneralReference.continuationMeasure hn p hp d₁ Set.univ ∧
      (∀ T : ℝ, d₁.bottom < T →
        essSup (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
          (volume.restrict (Ioo d₁.bottom T)) +
        ∫⁻ z in d₁.domain.carrier ×ˢ Ioo d₁.bottom T,
          ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume ≤
        2 * GeneralReference.continuationMeasure hn p hp d₁ Set.univ) ∧
      GeneralReference.continuationMeasure hn p hp d₁ Set.univ =
        GeneralReference.parabolicCapacity hn p hp d₁ := by
  classical
  dsimp only
  let d₁ : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let U : Set (Space n × ℝ) := GeneralReference.continuation d₁.domain d₁.bottom
  let ψ : GeneralReference.ObstacleDatum d₁.domain d₁.bottom :=
    GeneralReference.compactObstacle d₁
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ₀ : Measure U := GeneralReference.obstacleMeasure hn p hp d₁.domain d₁.bottom ψ
  let μ : Measure U := GeneralReference.continuationMeasure hn p hp d₁
  obtain ⟨a, ha, hψa, u, G, hu, hweak, hbound, hinitial, htrunc,
    hcoh, hidentity, hsupp, hmass, hfinite⟩ :=
      PParabolic.GeneralReference.obstacle_energy_test_regularization_fixed_data hn p hp d₁.domain d₁.bottom ψ
  have hμ : GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p d₁.domain d₁.bottom ψ) μ := by
    exact (GeneralReference.continuationMeasure_characterization
      hn p hp d₁ μ).mpr rfl
  have hμeq : μ₀ = μ := by
    exact (GeneralReference.obstacleMeasure_characterization
      hn p hp d₁.domain d₁.bottom ψ μ).mp hμ
  have hμsupport : μ.support ⊆ {z : U | z.val ∈ K} := by
    intro z hz
    have hz' : z ∈ μ₀.support := by
      simpa only [hμeq] using hz
    exact hsupp hz'
  have hKsubset : K ⊆ d₁.compactSet := by
    apply closure_minimal ?_ d₁.isCompact.isClosed
    intro z hz
    have hne : ψ.function z ≠ 0 := Function.mem_support.mp hz
    by_contra hnot
    have hzero : ψ.function z = 0 := by
      simp [ψ, GeneralReference.compactObstacle, hnot]
    exact hne hzero
  have hμsupportCompact : μ.support ⊆ {z : U | z.val ∈ d₁.compactSet} := by
    intro z hz
    exact hKsubset (hμsupport hz)
  have hmassEq : μ₀ (Subtype.val ⁻¹' K) = μ Set.univ := by
    calc
      μ₀ (Subtype.val ⁻¹' K) = μ₀ Set.univ := hmass.symm
      _ = μ Set.univ := congrArg (fun ν : Measure U => ν Set.univ) hμeq
  have hμfin : μ Set.univ < ⊤ := by
    rw [← hmassEq]
    exact hfinite
  have hheight (z : U) : 0 ≤ u z.val ∧ u z.val ≤ 1 := by
    obtain ⟨u₁, hu₁, _, _, hnonneg, hupper, _, _, _⟩ :=
      PParabolic.GeneralReference.balayage_properties hn p hp d₁.domain d₁.bottom ψ
    have hsame (z : U) : u z.val = u₁ z.val := by
      apply EReal.coe_injective
      calc
        (u z.val : EReal) = GeneralReference.balayage p d₁.domain d₁.bottom ψ z := hu z
        _ = (u₁ z.val : EReal) := (hu₁ z).symm
    have hn' := hnonneg z.val z.property
    have hu' := hupper 1 (by
      intro y
      by_cases hy : y ∈ d₁.compactSet <;> simp [ψ, GeneralReference.compactObstacle, hy, d₁])
      z.val z.property
    rw [hsame z]
    simpa [d₁] using ⟨hn', hu'⟩
  have hdata : PParabolic.GeneralReference.ObstacleEnergyData p d₁.domain d₁.bottom 1 u G := by
    refine ⟨by norm_num, hweak, ?_, hcoh, hinitial, ?_⟩
    · intro z hz
      exact hheight ⟨z, hz⟩
    · intro ε hε
      obtain ⟨N, hN, hfront, hzero, _⟩ := htrunc ε hε
      refine ⟨N, hN, hfront, ?_⟩
      intro x hx hxN t ht
      have hle := le_max_left (u (x, t) - ε) 0
      rw [hzero x hx hxN t ht] at hle
      linarith
  have hsource : μ₀ Set.univ = μ₀ (Subtype.val ⁻¹' K) ∧
      μ₀ (Subtype.val ⁻¹' K) < ⊤ ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z : U, φ.val z.val ∂μ₀ :=
    ⟨hmass, hfinite, hidentity⟩
  have hregularized := PParabolic.GeneralReference.obstacle_energy_test_regularization_of_data
    p d₁.domain d₁.bottom 1 u G μ₀ K hdata hsource
  have hselftest : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ T ∂volume.restrict (Ioi d₁.bottom),
        ∃ C : Set (Space n × ℝ), ∃ φ : ℕ → Analysis.smoothTestSubmodule U,
          IsCompact C ∧ C ⊆ U ∧
          (∀ j, tsupport (φ j).val ⊆ C) ∧
          (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ 1) ∧
          (∀ j,
            ((∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) =
              ∫ z : U, (φ j).val z.val ∂μ) ∧
            0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
            (∫ z : U, (φ j).val z.val ∂μ) ≤ (μ Set.univ).toReal) ∧
          Tendsto (fun j =>
            ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
            atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p d₁.domain d₁.bottom ε T u G)) := by
    intro ε hε
    filter_upwards [hregularized ε hε] with T hT
    obtain ⟨C, φ, hC, hCU, hsuppφ, hcapφ, hpair, _hgrad, hlim⟩ := hT
    refine ⟨C, φ, hC, hCU, hsuppφ, hcapφ, ?_, hlim⟩
    intro j
    constructor
    · calc
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) =
            ∫ z : U, (φ j).val z.val ∂μ₀ := (hidentity (φ j)).2
        _ = ∫ z : U, (φ j).val z.val ∂μ := by rw [hμeq]
    · constructor
      · rw [← hμeq]
        exact (hpair j).1
      · calc
          (∫ z : U, (φ j).val z.val ∂μ) =
              ∫ z : U, (φ j).val z.val ∂μ₀ := by rw [← hμeq]
          _ ≤ (μ₀ (Subtype.val ⁻¹' K)).toReal := by
            simpa only [one_mul] using (hpair j).2
          _ = (μ Set.univ).toReal := by rw [hmassEq]
  have hterm : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ T ∂volume.restrict (Ioi d₁.bottom),
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p d₁.domain d₁.bottom ε T u G ≤ (μ Set.univ).toReal := by
    intro ε hε
    filter_upwards [hselftest ε hε] with T hT
    obtain ⟨C, φ, hC, hCU, hsuppφ, hcapφ, hpair, hlim⟩ := hT
    have hpairBound (j : ℕ) :
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) ≤
          (μ Set.univ).toReal := by
      calc
        _ = ∫ z : U, (φ j).val z.val ∂μ := (hpair j).1
        _ ≤ (μ Set.univ).toReal := (hpair j).2.2
    have hlimBound : PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p d₁.domain d₁.bottom ε T u G ≤
        (μ Set.univ).toReal := by
      exact isClosed_Iic.mem_of_tendsto hlim (Eventually.of_forall hpairBound)
    exact hlimBound
  have hnonneg (z : U) : 0 ≤ u z.val := (hheight z).1
  have hsmu : AEStronglyMeasurable u (volume.restrict U) := hweak.1.1
  have hcollar : ∀ ε : ℝ, 0 < ε →
      ∃ N : Set (Space n), IsOpen N ∧ frontier d₁.domain.carrier ⊆ N ∧
        ∀ x ∈ d₁.domain.carrier, x ∈ N → ∀ t, d₁.bottom < t →
          max (u (x, t) - ε) 0 = 0 := by
    intro ε hε
    obtain ⟨N, hN, hfront, hzero, _⟩ := htrunc ε hε
    exact ⟨N, hN, hfront, hzero⟩
  obtain ⟨hgradInt, hgradBound, _hzeroGrad⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_global_energy p d₁.domain d₁.bottom
      (μ Set.univ).toReal u G ENNReal.toReal_nonneg hnonneg hinitial hcollar
      hsmu hcoh hterm
  have hprod :
      (volume.restrict d₁.domain.carrier).prod (volume.restrict (Ioi d₁.bottom)) =
        volume.restrict (d₁.domain.carrier ×ˢ Ioi d₁.bottom) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsect : ∀ᵐ t ∂volume.restrict (Ioi d₁.bottom),
      AEStronglyMeasurable (fun x => u (x, t)) (volume.restrict d₁.domain.carrier) := by
    have hsmu' : AEStronglyMeasurable u
        ((volume.restrict d₁.domain.carrier).prod (volume.restrict (Ioi d₁.bottom))) := by
      rw [hprod]
      simpa [U, GeneralReference.continuation] using hsmu
    exact hsmu'.prodMk_right
  let ε : ℕ → ℝ := (fun r : ℝ => r⁻¹) ∘
    (Nat.cast : ℕ → ℝ) ∘ (fun j : ℕ => j + 1)
  have hεpos (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htermAll : ∀ᵐ t ∂volume.restrict (Ioi d₁.bottom),
      ∀ j, PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p d₁.domain d₁.bottom (ε j) t u G ≤
        (μ Set.univ).toReal := by
    apply ae_all_iff.mpr
    intro j
    exact hterm (ε j) (hεpos j)
  have hEndpointAE : ∀ᵐ t ∂volume.restrict (Ioi d₁.bottom),
      (∫ x in d₁.domain.carrier, (1 / 2 : ℝ) * u (x, t) ^ 2) ≤
        (μ Set.univ).toReal := by
    filter_upwards [htermAll, hsect, ae_restrict_mem measurableSet_Ioi]
      with t hterms htMeas htIoi
    let f : ℕ → Space n → ℝ := fun j x =>
      (1 / 2 : ℝ) * max (u (x, t) - ε j) 0 ^ 2
    have hFI : ∀ j, AEStronglyMeasurable (f j) (volume.restrict d₁.domain.carrier) := by
      intro j
      have hcont : Continuous (fun r : ℝ =>
          (1 / 2 : ℝ) * max (r - ε j) 0 ^ 2) := by fun_prop
      have hmeas := hcont.comp_aestronglyMeasurable htMeas
      exact hmeas
    have hboundF : ∀ j, ∀ᵐ x ∂volume.restrict d₁.domain.carrier, ‖f j x‖ ≤ 1 / 2 := by
      intro j
      filter_upwards [ae_restrict_mem d₁.domain.geometry.1.measurableSet] with x hx
      have hxU : (x, t) ∈ U := ⟨hx, htIoi⟩
      have hux := hheight ⟨(x, t), hxU⟩
      dsimp [f]
      have hmax0 : 0 ≤ max (u (x, t) - ε j) 0 := le_max_right _ _
      have hmax1 : max (u (x, t) - ε j) 0 ≤ 1 :=
        max_le (by linarith [hux.2, (hεpos j).le]) (by norm_num)
      have hnonnegF : 0 ≤ (1 / 2 : ℝ) * max (u (x, t) - ε j) 0 ^ 2 := by positivity
      rw [abs_of_nonneg hnonnegF]
      nlinarith [sq_nonneg (max (u (x, t) - ε j) 0)]
    have hconstInt : Integrable (fun _ : Space n => (1 / 2 : ℝ))
        (volume.restrict d₁.domain.carrier) := by
      have hfinite : (volume.restrict d₁.domain.carrier) Set.univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        simpa using d₁.domain.geometry.2.2.1.measure_lt_top
      exact (integrable_const_iff).2
        (Or.inr ⟨hfinite⟩)
    have hfunlim : ∀ᵐ x ∂volume.restrict d₁.domain.carrier,
        Tendsto (fun j => f j x) atTop
          (𝓝 ((1 / 2 : ℝ) * u (x, t) ^ 2)) := by
      filter_upwards [ae_restrict_mem d₁.domain.geometry.1.measurableSet] with x hx
      have hxU : (x, t) ∈ U := ⟨hx, htIoi⟩
      have hux := hheight ⟨(x, t), hxU⟩
      have hcont : Continuous (fun r : ℝ =>
          (1 / 2 : ℝ) * max (u (x, t) - r) 0 ^ 2) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp hεt
      change Tendsto (fun j => (1 / 2 : ℝ) * max (u (x, t) - ε j) 0 ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * u (x, t) ^ 2))
      have hseq : Tendsto (fun j => (1 / 2 : ℝ) * max (u (x, t) - ε j) 0 ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * max (u (x, t) - 0) 0 ^ 2)) := by
        apply hlim.congr'
        filter_upwards [] with j
        rfl
      simpa [sub_zero, max_eq_left hux.1] using hseq
    have hDCT := tendsto_integral_of_dominated_convergence (fun _ => (1 / 2 : ℝ))
      hFI hconstInt hboundF hfunlim
    have hFnBound : ∀ j,
        (∫ x in d₁.domain.carrier, f j x) ≤ (μ Set.univ).toReal := by
      intro j
      have hT := hterms j
      unfold PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy at hT
      have hgradNonneg :
          0 ≤ ∫ z in d₁.domain.carrier ×ˢ Ioo d₁.bottom t,
            (if ε j < u z then ‖G z‖ ^ p.val else 0) := by
        apply setIntegral_nonneg
          (d₁.domain.geometry.1.measurableSet.prod measurableSet_Ioo)
        intro z hz
        split_ifs with h
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · positivity
      have hfirst :
          (1 / 2 : ℝ) * ∫ x, max (u (x, t) - ε j) 0 ^ 2
              ∂FunctionSpaces.spatialMeasure d₁.domain.carrier ≤ (μ Set.univ).toReal := by
        linarith
      have hfirstInt : (∫ x in d₁.domain.carrier, f j x) ≤
          (μ Set.univ).toReal := by
        simpa [f, FunctionSpaces.spatialMeasure, integral_const_mul] using hfirst
      exact hfirstInt
    have hlimBound := isClosed_Iic.mem_of_tendsto hDCT
      (Eventually.of_forall hFnBound)
    simpa only [Set.mem_Iic] using hlimBound
  have hgradENN :
      (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U) ≤ μ Set.univ := by
    have hnonnegPow : ∀ᵐ z ∂volume.restrict U, 0 ≤ ‖G z‖ ^ p.val :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← ofReal_integral_eq_lintegral_ofReal hgradInt hnonnegPow]
    calc
      ENNReal.ofReal (∫ z in U, ‖G z‖ ^ p.val) ≤
          ENNReal.ofReal ((μ Set.univ).toReal) := ENNReal.ofReal_le_ofReal hgradBound
      _ = μ Set.univ := ENNReal.ofReal_toReal (ne_of_lt hμfin)
  have hL2ENN :
      essSup (fun t => ∫⁻ x in d₁.domain.carrier,
        ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
        (volume.restrict (Ioi d₁.bottom)) ≤ μ Set.univ := by
    have hbounded : IsCoboundedUnder (· ≤ ·)
        (ae (volume.restrict (Ioi d₁.bottom)))
        (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2)) :=
      ⟨0, fun _ _ => bot_le⟩
    have hhalfInt : Integrable (fun _ : Space n => (1 / 2 : ℝ))
        (volume.restrict d₁.domain.carrier) := by
      have hfinite : (volume.restrict d₁.domain.carrier) Set.univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        simpa using d₁.domain.geometry.2.2.1.measure_lt_top
      exact (integrable_const_iff).2 (Or.inr ⟨hfinite⟩)
    have hAE : ∀ᵐ t ∂volume.restrict (Ioi d₁.bottom),
        (∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2)) ≤ μ Set.univ := by
      filter_upwards [hEndpointAE, hsect, ae_restrict_mem measurableSet_Ioi]
        with t hT htMeas htIoi
      have hfint : Integrable (fun x => (1 / 2 : ℝ) * u (x, t) ^ 2)
          (volume.restrict d₁.domain.carrier) := by
        have hmeas : AEStronglyMeasurable
            (fun x => (1 / 2 : ℝ) * u (x, t) ^ 2)
            (volume.restrict d₁.domain.carrier) := by
          have hcont : Continuous (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2) := by fun_prop
          exact hcont.comp_aestronglyMeasurable htMeas
        have hbound : ∀ᵐ x ∂volume.restrict d₁.domain.carrier,
            ‖(1 / 2 : ℝ) * u (x, t) ^ 2‖ ≤ 1 / 2 := by
          filter_upwards [ae_restrict_mem d₁.domain.geometry.1.measurableSet] with x hx
          have hz : (x, t) ∈ U := ⟨hx, htIoi⟩
          have hu' := hheight ⟨(x, t), hz⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [hu'.2, hu'.1]
        exact hhalfInt.mono' hmeas hbound
      have hnonneg : ∀ᵐ x ∂volume.restrict d₁.domain.carrier,
          0 ≤ (1 / 2 : ℝ) * u (x, t) ^ 2 := Eventually.of_forall fun _ => by positivity
      have hlin := ofReal_integral_eq_lintegral_ofReal hfint hnonneg
      have hreal := ENNReal.ofReal_le_ofReal hT
      rw [hlin] at hreal
      exact hreal.trans (ENNReal.ofReal_toReal (ne_of_lt hμfin)).le
    exact essSup_le_of_ae_le (μ Set.univ) hAE hbounded
  refine ⟨u, G, ?_, ?_, hweak, hcoh, ?_, ?_, ?_, hgradInt, hgradBound, ?_, ?_, ?_⟩
  · have hchar : (fun z : GeneralReference.cylinder d₁.toReferenceCylinder => u z.val) =
        GeneralReference.capacitaryPotential hn p hp d₁ := by
      apply (GeneralReference.capacitaryPotential_characterization
        hn p hp d₁ (fun z => u z.val)).mp
      intro z
      have hzU : z.val ∈ U := ⟨z.property.1, z.property.2.1⟩
      exact hu ⟨z.val, hzU⟩
    intro z
    exact congrFun hchar z
  · have hchar : (fun z : U => u z.val) =
        GeneralReference.continuationPotential hn p hp d₁ := by
      apply (GeneralReference.continuationPotential_characterization
        hn p hp d₁ (fun z => u z.val)).mp
      intro z
      exact hu z
    intro z
    exact congrFun hchar z
  · intro φ
    constructor
    · exact (hidentity φ).1
    · calc
        _ = ∫ z : U, φ.val z.val ∂μ₀ := (hidentity φ).2
        _ = ∫ z : U, φ.val z.val ∂μ := by rw [hμeq]
  · exact hμsupportCompact
  · exact hselftest
  · calc
      essSup (fun t => ∫⁻ x in d₁.domain.carrier,
          ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
          (volume.restrict (Ioi d₁.bottom)) +
        ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U ≤
          μ Set.univ + μ Set.univ := add_le_add hL2ENN hgradENN
      _ = 2 * μ Set.univ := by ring
  · intro T hT
    let Q : Set (Space n × ℝ) := d₁.domain.carrier ×ˢ Ioo d₁.bottom T
    let ftime : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in d₁.domain.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2)
    have htimeSub : Ioo d₁.bottom T ⊆ Ioi d₁.bottom := by
      intro t ht
      exact ht.1
    have htimeMeasure : volume.restrict (Ioo d₁.bottom T) ≤
        volume.restrict (Ioi d₁.bottom) := Measure.restrict_mono htimeSub le_rfl
    have htimeWindowBound : IsCoboundedUnder (· ≤ ·)
        (ae (volume.restrict (Ioo d₁.bottom T))) ftime :=
      ⟨0, fun _ _ => bot_le⟩
    have htimeRayBound : IsCoboundedUnder (· ≤ ·)
        (ae (volume.restrict (Ioi d₁.bottom))) ftime :=
      ⟨0, fun _ _ => bot_le⟩
    have htimeRayTop : IsBoundedUnder (· ≤ ·)
        (ae (volume.restrict (Ioi d₁.bottom))) ftime :=
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    have hess : essSup ftime (volume.restrict (Ioo d₁.bottom T)) ≤
        essSup ftime (volume.restrict (Ioi d₁.bottom)) :=
      essSup_mono_measure' htimeMeasure htimeWindowBound htimeRayTop
    have hQsub : Q ⊆ U := by
      rintro ⟨x, t⟩ ⟨hx, hbt, _⟩
      exact ⟨hx, hbt⟩
    have hQmeasure : volume.restrict Q ≤ volume.restrict U :=
      Measure.restrict_mono hQsub le_rfl
    have hgradLocal :
        (∫⁻ z in Q, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U := by
      exact lintegral_mono' hQmeasure fun _ => le_rfl
    calc
      essSup ftime (volume.restrict (Ioo d₁.bottom T)) +
          ∫⁻ z in Q, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume ≤
          essSup ftime (volume.restrict (Ioi d₁.bottom)) +
            ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict U :=
        add_le_add hess hgradLocal
      _ ≤ μ Set.univ + μ Set.univ := add_le_add hL2ENN hgradENN
      _ = 2 * μ Set.univ := by ring
  · calc
      μ Set.univ =
          GeneralReference.capacitaryMeasure hn p hp d₁
            (Subtype.val ⁻¹' d₁.compactSet) :=
        (PParabolic.GeneralReference.capacitaryMeasure_continuation
          hn p hp d₁).2.2.1
      _ = GeneralReference.parabolicCapacity hn p hp d₁ := rfl

end PParabolic.GeneralReference

end
