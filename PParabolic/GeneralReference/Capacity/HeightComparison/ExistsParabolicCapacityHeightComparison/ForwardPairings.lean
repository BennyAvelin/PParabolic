/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.MeasureTheory.Measure.Support
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation

import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardGradient
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SpatialContinuity
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.ForwardExponentialContinuity
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps

/-! Fixed finite-box, two-height forward Riesz and average-admissibility data for the parabolic capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem ae_avoid_bottoms (b : ℝ) {N : ℕ} (s : Fin N → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi b), ∀ j, t ≠ s j := by
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
    (measure_singleton (s j) : (volume.restrict (Ioi b)) {s j} = 0)

/-- For one fixed general-reference height, retain its weak gradient and identify its Riesz measure with the canonical continuation measure. -/
theorem forward_fixed_riesz_data {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) :
    let U := GeneralReference.continuation d.domain d.bottom
    let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
    ∃ H J : Space n × ℝ → HilbertVec n, ∃ μ : Measure U,
      IsWeakSupersolutionWith p U P H ∧
      (∀ z ∈ U, 0 ≤ P z ∧ P z ≤ d.height) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z) =
          ∫ z : U, φ.val z.val ∂μ) ∧
      μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧ μ univ < ⊤ ∧
      μ = GeneralReference.continuationMeasure hn p (Or.inr hp) d := by
  dsimp only
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  obtain ⟨u,hu,_hsuper,hweak,hnonneg,hbound,_hzero,_hstrip,_hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  obtain ⟨H,hweakWith⟩ :=
    PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU u |>.mp hweak
  have hreal : EqOn u P U := by
    intro z hz
    calc
      u z = ((u z : EReal).toReal) := by simp
      _ = (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z,hz⟩).toReal :=
        congrArg EReal.toReal (hu ⟨z,hz⟩)
      _ = P z := by simp [P, PParabolic.GeneralReference.compactBalayageToReal, U, hz]
  have hObstacle (z : Space n × ℝ) :
      (GeneralReference.compactObstacle d).function z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hPBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ P z ∧ P z ≤ d.height := by
    constructor
    · rw [← hreal hz]
      exact hnonneg z hz
    · rw [← hreal hz]
      exact hbound d.height hObstacle z hz
  have hweakP := IsWeakSupersolutionWith.congr_on hweakWith hU.measurableSet hreal
  have hmeasure :=
    PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient hU hweakP
  obtain ⟨hint, ν, hνloc, hνreg, hνrep⟩ := hmeasure
  have hRiesz : IsRieszMeasure p U P ν := by
    refine ⟨hνloc, hνreg, H, hweakP.1.hasCoherentSpatialGradient, ?_⟩
    intro φ
    exact ⟨hint φ, hνrep φ⟩
  have hpot : GeneralReference.IsPotentialRieszMeasure p U
      (fun z : U => GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z) ν := by
    refine ⟨hU, P, ?_, hRiesz⟩
    intro z
    have hrealz : u z.val = P z.val := hreal z.property
    rw [← hrealz]
    exact hu z
  have hchar := GeneralReference.continuationMeasure_characterization
    hn p (Or.inr hp) d ν
  have hνeq : ν = GeneralReference.continuationMeasure hn p (Or.inr hp) d :=
    hchar.mp hpot
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  have hμloc : IsLocallyFiniteMeasure μ := by
    change IsLocallyFiniteMeasure (GeneralReference.continuationMeasure hn p (Or.inr hp) d)
    rw [← hνeq]
    exact hνloc
  have hμreg : Measure.Regular μ := by
    change Measure.Regular (GeneralReference.continuationMeasure hn p (Or.inr hp) d)
    rw [← hνeq]
    exact hνreg
  let : Measure.Regular μ := hμreg
  have hprovider := PParabolic.Internal.TierC.capacitaryMeasure_continuation
    hn p (Or.inr hp) d
  have hμK : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
    dsimp [μ]
    exact hprovider.2.2.2.1.symm ▸ hprovider.2.2.2.2
  have hμae : ∀ᵐ z ∂μ, z ∈ Subtype.val ⁻¹' d.compactSet := by
    filter_upwards [Measure.support_mem_ae_of_regular] with z hz
    exact hprovider.2.1 hz
  have hμfin : μ univ < ⊤ :=
    (measure_mono_ae (hμae.mono (fun _ hz _ => hz))).trans_lt hμK
  refine ⟨H, H, μ, hweakP, hPBounds, hμloc, hμreg,
    hweakP.1.hasCoherentSpatialGradient, ?_, hprovider.2.1, hμfin, rfl⟩
  intro φ
  refine ⟨hint φ, ?_⟩
  change (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
    ∫ z : U, φ.val z.val ∂GeneralReference.continuationMeasure hn p (Or.inr hp) d
  rw [← hνeq]
  exact hνrep φ

/-- Retain both fixed height profiles and the canonical continuation measures used in their all-test Riesz representations. -/
theorem forward_pair_fixed_riesz_data {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let U := GeneralReference.continuation d.domain d.bottom
    let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let μOne := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
    let μLambda := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
    ∃ HOne HLambda JOne JLambda : Space n × ℝ → HilbertVec n,
      IsWeakSupersolutionWith p U POne HOne ∧
      IsWeakSupersolutionWith p U PLambda HLambda ∧
      (∀ z ∈ U, 0 ≤ POne z ∧ POne z ≤ 1) ∧
      (∀ z ∈ U, 0 ≤ PLambda z ∧ PLambda z ≤ lambda) ∧
      IsLocallyFiniteMeasure μOne ∧ Measure.Regular μOne ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) =
          ∫ z : U, φ.val z.val ∂μOne) ∧
      μOne.support ⊆ Subtype.val ⁻¹' d.compactSet ∧ μOne univ < ⊤ ∧
      IsLocallyFiniteMeasure μLambda ∧ Measure.Regular μLambda ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) =
          ∫ z : U, φ.val z.val ∂μLambda) ∧
      μLambda.support ⊆ Subtype.val ⁻¹' d.compactSet ∧ μLambda univ < ⊤ := by
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U := GeneralReference.continuation d.domain d.bottom
  let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let μOne := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
  let μLambda := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
  obtain ⟨HOne,JOne,μOne',hWOne,hBoundsOne,hLocOne,hRegOne,hCohOne,hRepOne,
    hSuppOne,hFinOne,hEqOne⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_fixed_riesz_data hn p hp dOne
  obtain ⟨HLambda,JLambda,μLambda',hWLambda,hBoundsLambda,hLocLambda,hRegLambda,
    hCohLambda,hRepLambda,hSuppLambda,hFinLambda,hEqLambda⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_fixed_riesz_data hn p hp dLambda
  rw [hEqOne] at hLocOne hRegOne hRepOne hSuppOne hFinOne
  rw [hEqLambda] at hLocLambda hRegLambda hRepLambda hSuppLambda hFinLambda
  refine ⟨HOne,HLambda,JOne,JLambda,hWOne,hWLambda,hBoundsOne,hBoundsLambda,
    hLocOne,hRegOne,
    hCohOne,hRepOne,hSuppOne,hFinOne,hLocLambda,hRegLambda,hCohLambda,
    hRepLambda,hSuppLambda,hFinLambda⟩

/-- The general-reference forward averages are continuous, satisfy the scalar height relation, and retain their almost-everywhere section derivatives. -/
theorem forward_average_admissibility {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda τ : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let U := GeneralReference.continuation d.domain d.bottom
    let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    let v : Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let avgOne : Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, (-lambda * q (z.1,u)) * Real.exp ((z.2-u)/τ)
    ContinuousOn avg U ∧ ContinuousOn v U ∧
      (∀ x t, avgOne (x,t) = -lambda * avg (x,t)) ∧
      (∀ᵐ x ∂volume.restrict d.domain.carrier,
        ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
          HasDerivAt (fun t => avgOne (x,t))
            ((avgOne (x,t)-(-lambda*q (x,t)))/τ) t) := by
  dsimp only
  classical
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U := GeneralReference.continuation d.domain d.bottom
  let UOne := GeneralReference.continuation dOne.domain dOne.bottom
  let ULambda := GeneralReference.continuation dLambda.domain dLambda.bottom
  let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let avgOne : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, (-lambda * q (z.1,u)) * Real.exp ((z.2-u)/τ)
  obtain ⟨uOne,uLambda,huOne,huLambda,w,hw,hval,hgrad,hderiv,_hprofile⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_average_gradient
      hn p hp d lambda hlambda hτ
  let qProfile : Space n × ℝ → ℝ := fun z => lambda * uOne z - uLambda z
  let avgProfile : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, qProfile (z.1,u) * Real.exp ((z.2-u)/τ)
  let avgOneProfile : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, (-lambda * qProfile (z.1,u)) * Real.exp ((z.2-u)/τ)
  have hrealOne : EqOn uOne POne UOne := by
    intro z hz
    calc
      uOne z = (GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) ⟨z,hz⟩).toReal :=
        congrArg EReal.toReal (huOne ⟨z,hz⟩)
      _ = POne z := by simp [POne, PParabolic.GeneralReference.compactBalayageToReal, UOne, dOne, hz]
  have hrealLambda : EqOn uLambda PLambda ULambda := by
    intro z hz
    calc
      uLambda z = (GeneralReference.balayage p dLambda.domain dLambda.bottom
          (GeneralReference.compactObstacle dLambda) ⟨z,hz⟩).toReal :=
        congrArg EReal.toReal (huLambda ⟨z,hz⟩)
      _ = PLambda z := by simp [PLambda, PParabolic.GeneralReference.compactBalayageToReal, ULambda, dLambda, hz]
  have hqEq' (x : Space n) (t : ℝ) (hx : x ∈ d.domain.carrier)
      (ht : d.bottom < t) : q (x,t) = qProfile (x,t) := by
    have hz : (x,t) ∈ UOne := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx,ht⟩
    have hzL : (x,t) ∈ ULambda := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx,ht⟩
    have h1 := hrealOne hz
    have hL := hrealLambda hzL
    simp only [q,qProfile]
    rw [h1,hL]
  have havgEq (x : Space n) (t : ℝ) (hx : x ∈ d.domain.carrier)
      (ht : d.bottom < t) : avg (x,t) = avgProfile (x,t) := by
    apply congrArg (fun r : ℝ => τ⁻¹ * r)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact congrArg (fun r : ℝ => r * Real.exp ((t-u)/τ))
      (hqEq' x u hx (ht.trans hu))
  have havgOneEq (x : Space n) (t : ℝ) (hx : x ∈ d.domain.carrier)
      (ht : d.bottom < t) : avgOne (x,t) = avgOneProfile (x,t) := by
    apply congrArg (fun r : ℝ => τ⁻¹ * r)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hqEq' x u hx (ht.trans hu)]
  have hproviderOne := PParabolic.Internal.TierC.balayage_properties
    hn p (Or.inr hp) dOne.domain dOne.bottom (GeneralReference.compactObstacle dOne)
  obtain ⟨uOne₀,huOne₀,hsuperOne₀,hweakOne₀,hnonnegOne₀,hboundOne₀,
    _hzeroOne₀,_hstripOne₀,_hoffOne₀⟩ := hproviderOne
  have hproviderLambda := PParabolic.Internal.TierC.balayage_properties
    hn p (Or.inr hp) dLambda.domain dLambda.bottom
      (GeneralReference.compactObstacle dLambda)
  obtain ⟨uLambda₀,huLambda₀,hsuperLambda₀,hweakLambda₀,hnonnegLambda₀,
    hboundLambda₀,_hzeroLambda₀,_hstripLambda₀,_hoffLambda₀⟩ := hproviderLambda
  have hEqOne₀ : EqOn uOne₀ uOne UOne := by
    intro z hz
    apply EReal.coe_injective
    exact (huOne₀ ⟨z,hz⟩).trans (huOne ⟨z,hz⟩).symm
  have hEqLambda₀ : EqOn uLambda₀ uLambda ULambda := by
    intro z hz
    apply EReal.coe_injective
    exact (huLambda₀ ⟨z,hz⟩).trans (huLambda ⟨z,hz⟩).symm
  have hEqOne₀E : EqOn (fun z => (uOne₀ z : EReal))
      (fun z => (uOne z : EReal)) UOne := by
    intro z hz
    exact congrArg (fun x : ℝ => (x : EReal)) (hEqOne₀ hz)
  have hEqLambda₀E : EqOn (fun z => (uLambda₀ z : EReal))
      (fun z => (uLambda z : EReal)) ULambda := by
    intro z hz
    exact congrArg (fun x : ℝ => (x : EReal)) (hEqLambda₀ hz)
  have hsuperOne := PParabolic.IsSuperparabolic.congr_on hsuperOne₀ hEqOne₀E
  have hsuperLambda := PParabolic.IsSuperparabolic.congr_on hsuperLambda₀ hEqLambda₀E
  have hmeas (x : Space n) (hx : x ∈ d.domain.carrier) :
      AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) := by
    have h1 := PParabolic.GeneralReference.aestronglyMeasurable_time_section_of_superparabolic
      p dOne.domain dOne.bottom uOne hsuperOne x hx
    have hL := PParabolic.GeneralReference.aestronglyMeasurable_time_section_of_superparabolic
      p dLambda.domain dLambda.bottom uLambda hsuperLambda x hx
    have hq : (fun t => q (x,t)) =ᵐ[volume.restrict (Ioi d.bottom)]
        (fun t => lambda * uOne (x,t) - uLambda (x,t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [qProfile] using hqEq' x t hx ht
    exact ((h1.const_mul lambda).sub hL).congr hq.symm
  have hbound (x : Space n) (hx : x ∈ d.domain.carrier) :
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom), |q (x,t)| ≤ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hzOne : (x,t) ∈ UOne := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx,ht⟩
    have hzLambda : (x,t) ∈ ULambda := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx,ht⟩
    have h1 := hnonnegOne₀ (x,t) hzOne
    have h1u : 0 ≤ uOne (x,t) ∧ uOne (x,t) ≤ 1 := by
      rw [← hEqOne₀ hzOne]
      exact ⟨h1, hboundOne₀ 1 (by
        intro y
        by_cases hy : y ∈ d.compactSet <;>
          simp [GeneralReference.compactObstacle,dOne,hy]) (x,t) hzOne⟩
    have hL := hnonnegLambda₀ (x,t) hzLambda
    have hLu : 0 ≤ uLambda (x,t) ∧ uLambda (x,t) ≤ lambda := by
      rw [← hEqLambda₀ hzLambda]
      exact ⟨hL, hboundLambda₀ lambda (by
        intro y
        by_cases hy : y ∈ d.compactSet <;>
          simp [GeneralReference.compactObstacle,dLambda,hy,hlambda.1.le])
        (x,t) hzLambda⟩
    rw [hqEq' x t hx ht]
    change |lambda * uOne (x,t) - uLambda (x,t)| ≤ 2
    apply abs_le.mpr
    constructor <;> nlinarith [hlambda.1.le, h1u.1, h1u.2, hLu.1, hLu.2]
  have hspatialOne := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.spatial_continuity_off_bottoms
    hn p hp dOne lo hi s T hInterior hst (by simpa [dOne] using hK)
  have hspatialLambda := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.spatial_continuity_off_bottoms
    hn p hp dLambda lo hi s T hInterior hst (by simpa [dLambda] using hK)
  obtain ⟨PspOne,hPspOne,hcontOne⟩ := hspatialOne
  obtain ⟨PspLambda,hPspLambda,hcontLambda⟩ := hspatialLambda
  have hspEqOne (t : ℝ) (ht : t ∈ Ioi d.bottom) (hne : ∀ j, t ≠ s j) :
      ContinuousOn (fun x => POne (x,t)) d.domain.carrier := by
    have hsp := hcontOne t ht hne
    apply hsp.congr
    intro x hx
    have hz : (x,t) ∈ UOne := ⟨hx,ht⟩
    have h1 : PspOne (x,t) = uOne (x,t) := by
      apply EReal.coe_injective
      exact (hPspOne ⟨(x,t),hz⟩).trans (huOne ⟨(x,t),hz⟩).symm
    have h2 : uOne (x,t) = POne (x,t) :=
      hrealOne hz
    exact (h1.trans h2).symm
  have hspEqLambda (t : ℝ) (ht : t ∈ Ioi d.bottom) (hne : ∀ j, t ≠ s j) :
      ContinuousOn (fun x => PLambda (x,t)) d.domain.carrier := by
    have hsp := hcontLambda t ht hne
    apply hsp.congr
    intro x hx
    have hz : (x,t) ∈ ULambda := ⟨hx,ht⟩
    have h1 : PspLambda (x,t) = uLambda (x,t) := by
      apply EReal.coe_injective
      exact (hPspLambda ⟨(x,t),hz⟩).trans (huLambda ⟨(x,t),hz⟩).symm
    have h2 : uLambda (x,t) = PLambda (x,t) :=
      hrealLambda hz
    exact (h1.trans h2).symm
  have hcontAE : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => q (x,t)) d.domain.carrier := by
    filter_upwards [ae_avoid_bottoms d.bottom s,
      ae_restrict_mem measurableSet_Ioi] with t hne ht
    exact (hspEqOne t ht hne).const_mul lambda |>.sub (hspEqLambda t ht hne)
  have hcontAvg :=
    PParabolic.Capacity.Internal.Necessity.continuousOn_forward_exponential_of_ae_spatial_slices
      d.domain.carrier d.bottom τ 2 hτ (by norm_num) (fun x t => q (x,t))
      hmeas hbound hcontAE
  have hconst (x : Space n) (t : ℝ) : avgOne (x,t) = -lambda * avg (x,t) := by
    simpa [avgOne,avg] using
      PParabolic.Capacity.Internal.Necessity.forward_exponential_const_mul
        (fun u => q (x,u)) (-lambda) τ t
  have hderivTarget :
      ∀ᵐ x ∂volume.restrict d.domain.carrier,
        ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
          HasDerivAt (fun t => avgOne (x,t))
            ((avgOne (x,t)-(-lambda*q (x,t)))/τ) t := by
    filter_upwards [hderiv, ae_restrict_mem d.domain.geometry.1.measurableSet] with x hxder hxD
    filter_upwards [hxder, ae_restrict_mem measurableSet_Ioi] with t ht htb
    have htb' : d.bottom < t := htb
    have hnear1 : (fun r => avg (x,r)) =ᶠ[𝓝 t] (fun r => avgProfile (x,r)) := by
      filter_upwards [Ioi_mem_nhds htb'] with r hr
      exact havgEq x r hxD hr
    have hnear2 : (fun r => avgOne (x,r)) =ᶠ[𝓝 t]
        (fun r => avgOneProfile (x,r)) := by
      filter_upwards [Ioi_mem_nhds htb'] with r hr
      exact havgOneEq x r hxD hr
    have hfirst := ht.congr_of_eventuallyEq hnear1
    have hfirst' : HasDerivAt (fun r => avg (x,r))
        ((avg (x,t)-q (x,t))/τ) t := by
      simpa only [havgEq x t hxD htb', hqEq' x t hxD htb'] using hfirst
    have hscaled := hfirst'.const_mul (-lambda)
    have hsecondNear : (fun r => avgOne (x,r)) =ᶠ[𝓝 t]
        (fun r => -lambda * avg (x,r)) := Filter.Eventually.of_forall (hconst x)
    have hsecond := hscaled.congr_of_eventuallyEq hsecondNear
    have hsecond' : HasDerivAt (fun r => avgOne (x,r))
        ((avgOne (x,t)-(-lambda*q (x,t)))/τ) t := by
      have hslope :
          (avgOne (x,t)-(-lambda*q (x,t)))/τ =
            -lambda * ((avg (x,t)-q (x,t))/τ) := by
        rw [hconst x t]
        ring
      rw [hslope]
      exact hsecond
    exact ⟨hfirst',hsecond'⟩
  refine ⟨?_, ?_, ?_, hderivTarget⟩
  · simpa only [avg,U,GeneralReference.continuation] using hcontAvg
  · have hθcont : ContinuousOn (fun z : Space n × ℝ => θ z.2) U :=
      (hθ.continuous.comp continuous_snd).continuousOn
    have havg : ContinuousOn avg U := by
      simpa only [avg,U,GeneralReference.continuation] using hcontAvg
    change ContinuousOn (fun z : Space n × ℝ => θ z.2 * avg z) U
    exact hθcont.mul havg
  · intro x t
    exact hconst x t

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
