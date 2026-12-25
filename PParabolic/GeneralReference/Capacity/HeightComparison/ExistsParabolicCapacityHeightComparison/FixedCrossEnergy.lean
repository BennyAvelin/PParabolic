/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.FunctionSpaces.TimeDependent.ForwardExponential
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Equation.Weak.Testing.PairingLimits
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairings
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.CrossSourceCancellation
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
public import PParabolic.GeneralReference.Continuation.BalayageOrder

/-! Fixed two-height cross-energy data for the capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal
open PParabolic.Internal.TierC

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem flux_pairing_holder
    (p : Exponent) {n : ℕ} (μ : Measure (Space n × ℝ))
    (G H : Space n × ℝ → HilbertVec n)
    (hG : MemLp G p.q μ) (hH : MemLp H p.q μ) :
    Integrable (fun z => inner ℝ (Equation.pFlux p (G z)) (H z)) μ ∧
    |∫ z, inner ℝ (Equation.pFlux p (G z)) (H z) ∂μ| ≤
      (∫ z, ‖G z‖ ^ p.val ∂μ)^((p.val-1)/p.val) *
        (∫ z, ‖H z‖ ^ p.val ∂μ)^(1/p.val) := by
  have hflux : MemLp (fun z => Equation.pFlux p (G z)) p.dual.q μ :=
    Equation.Internal.memLp_pFlux p hG
  refine ⟨Analysis.Internal.integrable_dual_inner p hflux hH, ?_⟩
  let g := hG.toLp G
  let h := hH.toLp H
  have hEg : ‖g‖ ^ p.val = ∫ z, ‖G z‖ ^ p.val ∂μ := by
    rw [Analysis.Internal.lp_norm_rpow_integral p g]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with z hz
    rw [hz]
  have hEh : ‖h‖ ^ p.val = ∫ z, ‖H z‖ ^ p.val ∂μ := by
    rw [Analysis.Internal.lp_norm_rpow_integral p h]
    apply integral_congr_ae
    filter_upwards [hH.coeFn_toLp] with z hz
    rw [hz]
  have hrootG : (∫ z, ‖G z‖ ^ p.val ∂μ)^((p.val-1)/p.val) =
      ‖g‖^(p.val-1) := by
    rw [← hEg, ← Real.rpow_mul (norm_nonneg g)]
    have he : p.val * ((p.val-1)/p.val) = p.val-1 := by
      field_simp [p.pos.ne']
    rw [he]
  have hrootH : (∫ z, ‖H z‖ ^ p.val ∂μ)^(1/p.val) = ‖h‖ := by
    rw [← hEh, ← Real.rpow_mul (norm_nonneg h), mul_one_div_cancel p.pos.ne',
      Real.rpow_one]
  rw [hrootG, hrootH]
  have hh := Existence.Internal.abs_integral_pFlux_inner_le p g h
  have he : (∫ z, inner ℝ (Equation.pFlux p (g z)) (h z) ∂μ) =
      ∫ z, inner ℝ (Equation.pFlux p (G z)) (H z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with z hzG hzH
    rw [hzG, hzH]
  rw [he] at hh
  exact hh

private theorem continuation_gradient_future_memLp
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (G : Space n × ℝ → HilbertVec n)
    (hG : MemLp G p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)))
    (τ : ℝ) (hτ : 0 < τ) :
    MemLp (fun z : Space n × ℝ => ∫ u in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-u)/τ)) • G (z.1,u)) p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) := by
  let D := d.domain.carrier
  let U := GeneralReference.continuation d.domain d.bottom
  let S : Set (Space n × ℝ) := Set.univ ×ˢ Ioi d.bottom
  let Gext : Space n × ℝ → HilbertVec n := S.indicator G
  have hmeasure : ((volume.restrict D).prod volume).restrict S =
      volume.restrict U := by
    rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
      (s := Set.univ) (t := Ioi d.bottom)]
    simp only [Measure.restrict_univ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hext : MemLp Gext p.q ((volume.restrict D).prod volume) := by
    change MemLp (S.indicator G) p.q ((volume.restrict D).prod volume)
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,
      hmeasure]
    exact hG
  have hle : volume.restrict U ≤ (volume.restrict D).prod volume := by
    rw [← hmeasure]
    exact Measure.restrict_le_self
  have havg := (PParabolic.Capacity.Internal.memLp_forward_exponential_future
    (volume.restrict D) p hext hτ).mono_measure hle
  apply (memLp_congr_ae ?_).mp havg
  have hopen : MeasurableSet U := d.domain.geometry.1.prod isOpen_Ioi |>.measurableSet
  filter_upwards [ae_restrict_mem hopen] with z hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have huS : (z.1,u) ∈ S := ⟨mem_univ _, by
    change d.bottom < u
    exact lt_trans hz.2 hu⟩
  rw [show Gext (z.1,u) = G (z.1,u) from indicator_of_mem huS _]

private theorem regularized_flux_integrability
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (lambda τ : ℝ) (hτ : 0 < τ)
    (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hJOne : MemLp JOne p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)))
    (hJLambda : MemLp JLambda p.q
      (volume.restrict (GeneralReference.continuation d.domain d.bottom))) :
    let U := GeneralReference.continuation d.domain d.bottom
    let W : Space n × ℝ → HilbertVec n := fun z =>
      lambda • (∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)) -
      ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)
    MemLp W p.q (volume.restrict U) ∧
    Integrable (fun z => inner ℝ (Equation.pFlux p (JOne z)) (W z))
      (volume.restrict U) ∧
    Integrable (fun z => inner ℝ (Equation.pFlux p (JLambda z)) (W z))
      (volume.restrict U) := by
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let AOne : Space n × ℝ → HilbertVec n := fun z =>
    ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)
  let ALambda : Space n × ℝ → HilbertVec n := fun z =>
    ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)
  let W : Space n × ℝ → HilbertVec n := fun z => lambda • AOne z - ALambda z
  have hAOne : MemLp AOne p.q (volume.restrict U) :=
    continuation_gradient_future_memLp p d JOne hJOne τ hτ
  have hALambda : MemLp ALambda p.q (volume.restrict U) :=
    continuation_gradient_future_memLp p d JLambda hJLambda τ hτ
  have hW : MemLp W p.q (volume.restrict U) :=
    (hAOne.const_smul lambda).sub hALambda
  refine ⟨hW, ?_, ?_⟩
  · exact Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJOne) hW
  · exact Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJLambda) hW

/-- For the two heights, the canonical continuation measures share a pair of Riesz witnesses. These witnesses satisfy box contact, top-slice nullity, energy positivity, Hölder bounds, signed source cancellation, and integrability of the regularized flux pairings at each positive time scale. -/
theorem source_height_cross_energy_fixed_data {n N : ℕ}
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
        Icc (s j) (T j))) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let U := GeneralReference.continuation d.domain d.bottom
    let C : Fin N → Set (Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
    let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) →
      POne z = 1 ∧ PLambda z = lambda ∧ q z = 0) ∧
    ∃ (μOne μLambda : Measure U)
      (JOne JLambda : Space n × ℝ → HilbertVec n),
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
          (volume.restrict U)) := by
  classical
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U := GeneralReference.continuation d.domain d.bottom
  let μOne : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
  let μLambda : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
  let C : Fin N → Set (Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
  let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  obtain ⟨HOne, HLambda, JOne, JLambda, hWeakOne, hWeakLambda,
      _hBoundOne, _hBoundLambda, hLocOne, hRegOne, hCohOne, hRepOne,
      _hSuppOne, _hFiniteOne, hLocLambda, hRegLambda, hCohLambda,
      hRepLambda, _hSuppLambda, _hFiniteLambda⟩ :=
    forward_pair_fixed_riesz_data hn p hp d lambda hlambda
  obtain ⟨_aOne, _haOne, _ψOne, vOneEnergy, HOneEnergy, hvOneEnergy, _hweakOneEnergy,
      _hboundOneEnergy, _hinitialOne, hCohOneEnergy, _hidentityOne,
      _hsupportOne, _hmassOne, _hfiniteOne, hEnergyOne, _hEnergyBoundOne,
      _hzeroOne, _hprofilesOne⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dOne.domain dOne.bottom
      (GeneralReference.compactObstacle dOne)
  obtain ⟨_aLambda, _haLambda, _ψLambda, vLambdaEnergy, HLambdaEnergy, hvLambdaEnergy,
      _hweakLambdaEnergy, _hboundLambdaEnergy, _hinitialLambda,
      hCohLambdaEnergy, _hidentityLambda, _hsupportLambda, _hmassLambda,
      _hfiniteLambda, hEnergyLambda, _hEnergyBoundLambda, _hzeroLambda,
      _hprofilesLambda⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dLambda.domain dLambda.bottom
      (GeneralReference.compactObstacle dLambda)
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hUOne : GeneralReference.continuation dOne.domain dOne.bottom = U := by
    ext z
    simp [U, dOne, GeneralReference.continuation]
  have hULambda : GeneralReference.continuation dLambda.domain dLambda.bottom = U := by
    ext z
    simp [U, dLambda, GeneralReference.continuation]
  have hHOneMem : MemLp HOneEnergy p.q (volume.restrict U) := by
    rw [← hUOne]
    exact (integrable_norm_rpow_iff hCohOneEnergy.1 p.q_ne_zero p.q_lt_top.ne).mp
      (by simpa only [p.q_toReal] using hEnergyOne)
  have hHLambdaMem : MemLp HLambdaEnergy p.q (volume.restrict U) := by
    rw [← hULambda]
    exact (integrable_norm_rpow_iff hCohLambdaEnergy.1 p.q_ne_zero p.q_lt_top.ne).mp
      (by simpa only [p.q_toReal] using hEnergyLambda)
  have hrealOne : ∀ z ∈ U, vOneEnergy z = POne z := by
    intro z hz
    have hzOne : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [dOne, U, GeneralReference.continuation] using hz
    have h := congrArg EReal.toReal (hvOneEnergy ⟨z, hzOne⟩)
    simpa [POne, PParabolic.GeneralReference.compactBalayageToReal, hzOne] using h
  have hrealLambda : ∀ z ∈ U, vLambdaEnergy z = PLambda z := by
    intro z hz
    have hzLambda : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [dLambda, U, GeneralReference.continuation] using hz
    have h := congrArg EReal.toReal (hvLambdaEnergy ⟨z, hzLambda⟩)
    simpa [PLambda, PParabolic.GeneralReference.compactBalayageToReal, hzLambda] using h
  have hCohOneEnergy' := PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hCohOneEnergy hrealOne
  have hCohLambdaEnergy' :=
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hCohLambdaEnergy hrealLambda
  have hJOneEq : HOne =ᵐ[volume.restrict U] JOne :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU POne HOne JOne hWeakOne hCohOne
  have hJLambdaEq : HLambda =ᵐ[volume.restrict U] JLambda :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU PLambda HLambda JLambda hWeakLambda hCohLambda
  have hEnergyOneEq : HOne =ᵐ[volume.restrict U] HOneEnergy :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU POne HOne HOneEnergy hWeakOne hCohOneEnergy'
  have hEnergyLambdaEq : HLambda =ᵐ[volume.restrict U] HLambdaEnergy :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU PLambda HLambda HLambdaEnergy hWeakLambda hCohLambdaEnergy'
  have hJOneMem : MemLp JOne p.q (volume.restrict U) :=
    (memLp_congr_ae (hEnergyOneEq.symm.trans hJOneEq)).mp hHOneMem
  have hJLambdaMem : MemLp JLambda p.q (volume.restrict U) :=
    (memLp_congr_ae (hEnergyLambdaEq.symm.trans hJLambdaEq)).mp hHLambdaMem
  have hKOne : dOne.compactSet = ⋃ j : Fin N, (C j ×ˢ Icc (s j) (T j)) := by
    simpa [dOne, C] using hK
  have hKLambda : dLambda.compactSet = ⋃ j : Fin N,
      (C j ×ˢ Icc (s j) (T j)) := by
    simpa [dLambda, C] using hK
  obtain ⟨hContactOne, _hTubeOne, hTopOne⟩ :=
    box_contact hn p hp dOne lo hi s T hInterior hst hKOne
  obtain ⟨hContactLambda, _hTubeLambda, hTopLambda⟩ :=
    box_contact hn p hp dLambda lo hi s T hInterior hst hKLambda
  have hContact : ∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) →
      POne z = 1 ∧ PLambda z = lambda ∧ q z = 0 := by
    intro j z hz
    have hzBox : z ∈
        (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))) ×ˢ
          Ioc (s j) (T j) := by
      simpa [C] using hz
    let zOne : GeneralReference.continuation dOne.domain dOne.bottom := by
      refine ⟨z, ?_⟩
      have hzK : z ∈ d.compactSet := by
        rw [hK]
        exact mem_iUnion.mpr ⟨j, ⟨hzBox.1, ⟨hzBox.2.1.le, hzBox.2.2⟩⟩⟩
      have hzu := d.subset hzK
      change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
      have hztop : d.bottom < z.2 := by
        simp only [GeneralReference.cylinder, spaceTimeCylinder, Set.mem_prod] at hzu
        exact hzu.2.1
      exact ⟨hzu.1, hztop⟩
    let zLambda : GeneralReference.continuation dLambda.domain dLambda.bottom := by
      refine ⟨z, ?_⟩
      have hzK : z ∈ d.compactSet := by
        rw [hK]
        exact mem_iUnion.mpr ⟨j, ⟨hzBox.1, ⟨hzBox.2.1.le, hzBox.2.2⟩⟩⟩
      have hzu := d.subset hzK
      change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
      have hztop : d.bottom < z.2 := by
        simp only [GeneralReference.cylinder, spaceTimeCylinder, Set.mem_prod] at hzu
        exact hzu.2.1
      exact ⟨hzu.1, hztop⟩
    have hP1' := hContactOne j zOne (by simpa [C] using hz)
    have hPL' := hContactLambda j zLambda (by simpa [C] using hz)
    have hP1 : POne z = 1 := by
      change (if hz : z ∈ GeneralReference.continuation dOne.domain dOne.bottom then
        (GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) ⟨z, hz⟩).toReal else 0) = 1
      rw [dif_pos zOne.property]
      have h := congrArg EReal.toReal hP1'
      simpa using h
    have hPL : PLambda z = lambda := by
      change (if hz : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom then
        (GeneralReference.balayage p dLambda.domain dLambda.bottom
          (GeneralReference.compactObstacle dLambda) ⟨z, hz⟩).toReal else 0) = lambda
      rw [dif_pos zLambda.property]
      have h := congrArg EReal.toReal hPL'
      simpa using h
    refine ⟨hP1, hPL, ?_⟩
    simp [q, hP1, hPL]
  obtain ⟨_hCollarOne, _hCollarLambda, _hAverageBound, hBoundedPairings, _hCutoff⟩ :=
    cross_source_cancellation hn p hp d lambda hlambda
      lo hi s T hInterior hst hK
  have hPair := hBoundedPairings (fun _ : U => 1) 1 measurable_const
    (by norm_num) (by intro z; simp)
  have hSource : Tendsto (fun τ : ℝ =>
      (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μOne) +
      ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [q, μOne, μLambda] using hPair.1.add hPair.2
  refine ⟨hContact, μOne, μLambda, JOne, JLambda,
    hLocOne, hRegOne, hCohOne, hRepOne,
    hLocLambda, hRegLambda, hCohLambda, hRepLambda,
    hJOneMem, hJLambdaMem,
    (flux_pairing_holder p (volume.restrict U) JOne JLambda
      hJOneMem hJLambdaMem).2,
    (flux_pairing_holder p (volume.restrict U) JLambda JOne
      hJLambdaMem hJOneMem).2,
    ?_, ?_, ?_, hSource, ?_⟩
  · intro j
    constructor
    · simpa [C, μOne, dOne, U] using hTopOne j
    · simpa [C, μLambda, dLambda, U] using hTopLambda j
  · exact integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  · exact integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  · intro τ hτ
    simpa only [U, Pi.smul_apply, smul_eq_mul] using
      regularized_flux_integrability p d lambda τ hτ JOne JLambda
        hJOneMem hJLambdaMem

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
