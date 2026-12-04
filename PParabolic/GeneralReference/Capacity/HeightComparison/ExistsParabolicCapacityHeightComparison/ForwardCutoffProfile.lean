/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation

import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardGradient
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairings
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardRieszComposition
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy

/-! Fixed cutoff forward-average profiles for the capacity-height comparison proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem cutoff_has_energy_smul {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {a b : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (c : ℝ) :
    Equation.LocalEnergy.Weak.HasEnergyOn p D a b
      (fun z => c * u z) (fun z => c • G z) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using h.value_memLp.const_mul c
  · exact h.gradient_memLp.const_smul c
  · filter_upwards [h.weakGradient] with t ht
    simpa only [smul_eq_mul, PiLp.smul_apply] using
      FunctionSpaces.Internal.weakGradient_smul c ht

private theorem cutoff_spatial_bounded {n : ℕ}
    {D : Set (Space n)} {a b : ℝ}
    (_hD : IsOpen D) (hab : a < b)
    (hcompact : IsCompact (closure (spaceTimeCylinder D a b))) :
    Bornology.IsBounded D := by
  have hclosure : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hprod : Bornology.IsBounded (closure D ×ˢ Icc a b) := by
    rw [← hclosure]
    exact hcompact.isBounded
  have hDbar : Bornology.IsBounded (closure D) :=
    hprod.fst_of_prod (nonempty_Icc.mpr hab.le)
  exact hDbar.subset subset_closure

/-- Package the literal
cutoff forward average, its raw-gradient zero-trace slices, and its weak time
derivative on the general reference cylinder. -/
theorem forward_cutoff_profile {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)))
    (_hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a c)
    (HOne HLambda JOne JLambda : Space n × ℝ → HilbertVec n)
    (hweakOne : IsWeakSupersolutionWith p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := 1, height_pos := by norm_num }) HOne)
    (hweakLambda : IsWeakSupersolutionWith p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := lambda, height_pos := hlambda.1 }) HLambda)
    (hboundOne : ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      0 ≤ PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := 1, height_pos := by norm_num } z ∧
      PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := 1, height_pos := by norm_num } z ≤ 1)
    (hboundLambda : ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      0 ≤ PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := lambda, height_pos := hlambda.1 } z ∧
      PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := lambda, height_pos := hlambda.1 } z ≤ lambda)
    (hcohOne : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := 1, height_pos := by norm_num }) JOne)
    (hcohLambda : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p
        { d with height := lambda, height_pos := hlambda.1 }) JLambda) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let D := d.domain.carrier
    let U := GeneralReference.continuation d.domain d.bottom
    let Q := D ×ˢ Ioo a c
    let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let F : Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let G : Space n × ℝ → HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HOne (z.1,s)) -
        ∫ s in Ioi z.2,
          (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HLambda (z.1,s))
    let L : Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    MemLp HOne p.q (volume.restrict U) ∧
    MemLp HLambda p.q (volume.restrict U) ∧
    MemLp JOne p.q (volume.restrict U) ∧
    MemLp JLambda p.q (volume.restrict U) ∧
    ContinuousOn F U ∧
    MemLp F p.q (volume.restrict Q) ∧
    MemLp G p.q (volume.restrict Q) ∧
    MemLp L 2 (volume.restrict Q) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict Q, |F z| ≤ M) ∧
    (∃ α₀ β₀ : ℝ, a < α₀ ∧ α₀ < β₀ ∧ β₀ < c ∧
      ∀ x ∈ D, ∀ t, t ∉ Icc α₀ β₀ →
        F (x,t) = 0 ∧ G (x,t) = 0 ∧ L (x,t) = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ w : FunctionSpaces.W10pFunction D p.q,
        (fun x => F (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict D]
          (fun x => HilbertVec.ofVec (w.grad x))) ∧
    (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, F z * Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in Q, L z * φ z)) := by
  classical
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let D : Set (Space n) := d.domain.carrier
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let POne : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let F : Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let G : Space n × ℝ → HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ s in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HOne (z.1,s)) -
      ∫ s in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HLambda (z.1,s))
  let L : Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  have hU : IsOpen U := by
    change IsOpen (D ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hweakOne' : IsWeakSupersolutionWith p U POne HOne := by
    exact hweakOne
  have hweakLambda' : IsWeakSupersolutionWith p U PLambda HLambda := by
    exact hweakLambda
  have hcohOne' : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne := by
    exact hcohOne
  have hcohLambda' : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda := by
    exact hcohLambda
  obtain ⟨aOne, haOne, hψOne, vOne, GC1One, hvOne, hweakC1One,
      hboundC1One, _hinitialOne, hcohC1One, _hidentityOne, _hsupportOne,
      _hmassOne, _hfiniteOne, hEnergyOne, _hEnergyBoundOne, _hzeroOne,
      _hprofilesOne⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dOne.domain dOne.bottom
      (GeneralReference.compactObstacle dOne)
  obtain ⟨aLambda, haLambda, hψLambda, vLambda, GC1Lambda, hvLambda,
      hweakC1Lambda, hboundC1Lambda, _hinitialLambda, hcohC1Lambda,
      _hidentityLambda, _hsupportLambda, _hmassLambda, _hfiniteLambda,
      hEnergyLambda, _hEnergyBoundLambda, _hzeroLambda, _hprofilesLambda⟩ :=
    PParabolic.GeneralReference.obstacle_zero_trace_limit hn p (Or.inr hp) dLambda.domain dLambda.bottom
      (GeneralReference.compactObstacle dLambda)
  have hPOneMeas : AEStronglyMeasurable POne (volume.restrict U) :=
    hweakOne'.1.1
  have hPLambdaMeas : AEStronglyMeasurable PLambda (volume.restrict U) :=
    hweakLambda'.1.1
  have hqMeas : AEStronglyMeasurable q (volume.restrict U) :=
    (hPOneMeas.const_mul lambda).sub hPLambdaMeas
  have hvOneEq : ∀ z : U, vOne z.val = POne z.val := by
    intro z
    have hz : z.val ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [U, dOne, GeneralReference.continuation] using z.property
    have h := hvOne ⟨z.val, hz⟩
    have hr := congrArg EReal.toReal h
    simpa [POne, PParabolic.GeneralReference.compactBalayageToReal, dOne, hz] using hr
  have hvLambdaEq : ∀ z : U, vLambda z.val = PLambda z.val := by
    intro z
    have hz : z.val ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [U, dLambda, GeneralReference.continuation] using z.property
    have h := hvLambda ⟨z.val, hz⟩
    have hr := congrArg EReal.toReal h
    simpa [PLambda, PParabolic.GeneralReference.compactBalayageToReal, dLambda, hz] using hr
  have hcohC1One' :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne GC1One := by
    change Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U vOne GC1One at hcohC1One
    exact PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hcohC1One (fun z hz => hvOneEq ⟨z,hz⟩)
  have hcohC1Lambda' :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda GC1Lambda := by
    change Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U vLambda GC1Lambda at hcohC1Lambda
    exact PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hcohC1Lambda (fun z hz => hvLambdaEq ⟨z,hz⟩)
  have hGC1OneMem : MemLp GC1One p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hcohC1One.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergyOne
  have hGC1LambdaMem : MemLp GC1Lambda p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hcohC1Lambda.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergyLambda
  obtain ⟨GcanOne, hGcanOneMeas, hGcanOneEnergy, _hGcanOnePair,
      huniqOne⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU POne
      hweakOne'.1.localBochnerSobolev
  have hGC1OneEqCan : GC1One =ᵐ[volume.restrict U] GcanOne :=
    (huniqOne GC1One hcohC1One'.1 hcohC1One'.2).1.symm
  have hJOneEqCan : JOne =ᵐ[volume.restrict U] GcanOne :=
    (huniqOne JOne hcohOne'.1 hcohOne'.2).1.symm
  obtain ⟨GcanLambda, _hGcanLambdaMeas, _hGcanLambdaEnergy,
      _hGcanLambdaPair, huniqLambda⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU PLambda
      hweakLambda'.1.localBochnerSobolev
  have hGC1LambdaEqCan : GC1Lambda =ᵐ[volume.restrict U] GcanLambda :=
    (huniqLambda GC1Lambda hcohC1Lambda'.1 hcohC1Lambda'.2).1.symm
  have hJLambdaEqCan : JLambda =ᵐ[volume.restrict U] GcanLambda :=
    (huniqLambda JLambda hcohLambda'.1 hcohLambda'.2).1.symm
  have hJOneMem : MemLp JOne p.q (volume.restrict U) :=
    hGC1OneMem.ae_eq (hGC1OneEqCan.trans hJOneEqCan.symm)
  have hHOneEqJOne : HOne =ᵐ[volume.restrict U] JOne :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU POne HOne JOne hweakOne' hcohOne'
  have hHOneMem : MemLp HOne p.q (volume.restrict U) :=
    hJOneMem.ae_eq hHOneEqJOne.symm
  have hJLambdaMem : MemLp JLambda p.q (volume.restrict U) :=
    hGC1LambdaMem.ae_eq (hGC1LambdaEqCan.trans hJLambdaEqCan.symm)
  have hHLambdaEqJLambda : HLambda =ᵐ[volume.restrict U] JLambda :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hU PLambda HLambda JLambda hweakLambda' hcohLambda'
  have hHLambdaMem : MemLp HLambda p.q (volume.restrict U) :=
    hJLambdaMem.ae_eq hHLambdaEqJLambda.symm
  obtain ⟨uOne,uLambda,huOne,huLambda,w,hw,hval,hgrad,hderiv,
      Gavg,hGavgMem,hGsection,havgProfile⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_average_gradient hn p hp d lambda hlambda hτ
  have huOneEq : ∀ z : U, uOne z.val = POne z.val := by
    intro z
    have hzOne : z.val ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [U, dOne, GeneralReference.continuation] using z.property
    have heq : (uOne z.val : EReal) = (vOne z.val : EReal) :=
      (huOne ⟨z.val,hzOne⟩).trans (hvOne ⟨z.val,hzOne⟩).symm
    exact (EReal.coe_injective heq).trans (hvOneEq z)
  have huLambdaEq : ∀ z : U, uLambda z.val = PLambda z.val := by
    intro z
    have hzLambda : z.val ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [U, dLambda, GeneralReference.continuation] using z.property
    have heq : (uLambda z.val : EReal) = (vLambda z.val : EReal) :=
      (huLambda ⟨z.val,hzLambda⟩).trans (hvLambda ⟨z.val,hzLambda⟩).symm
    exact (EReal.coe_injective heq).trans (hvLambdaEq z)
  let qProfile : Space n × ℝ → ℝ := fun z => lambda * uOne z - uLambda z
  let Hbar : Space n × ℝ → HilbertVec n := fun z => lambda • HOne z - HLambda z
  let QGrad : Space n × ℝ → HilbertVec n := fun z => lambda • JOne z - JLambda z
  have hqProfileEq : ∀ z ∈ U, q z = qProfile z := by
    intro z hz
    have hu1 := huOneEq ⟨z,hz⟩
    have huL := huLambdaEq ⟨z,hz⟩
    dsimp [q,qProfile]
    rw [hu1,huL]
  have hqBound : ∀ z ∈ U, |q z| ≤ lambda := by
    intro z hz
    have hzOne : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [U, dOne, GeneralReference.continuation] using hz
    have hzLambda : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [U, dLambda, GeneralReference.continuation] using hz
    have h1 := hboundOne z hz
    have hL := hboundLambda z hz
    have hmul0 : 0 ≤ lambda * POne z := mul_nonneg hlambda.1.le h1.1
    have hmul1 : lambda * POne z ≤ lambda := by
      nlinarith [mul_le_mul_of_nonneg_left h1.2 hlambda.1.le]
    have hqv : -lambda ≤ q z ∧ q z ≤ lambda := by
      dsimp [q]
      constructor <;> nlinarith [hmul0,hmul1,hL.1,hL.2]
    exact abs_le.mpr hqv
  have hQGradMem : MemLp QGrad p.q (volume.restrict U) :=
    (hJOneMem.const_smul lambda).sub hJLambdaMem
  have hQGradCoherent :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U q QGrad := by
    refine ⟨hQGradMem.aestronglyMeasurable,?_⟩
    intro E hE b T hbT hc hs
    have hbE := cutoff_spatial_bounded hE hbT hc
    have hOne := hcohOne'.2 E hE b T hbT hc hs
    have hLambda := hcohLambda'.2 E hE b T hbT hc hs
    have hOneScaled := cutoff_has_energy_smul p hOne lambda
    have hsub := Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub
      hE hbE hOneScaled hLambda
    simpa only [q,QGrad,Pi.sub_apply] using hsub
  have hvalQ : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => q (x,t) := by
    filter_upwards [hval,ae_restrict_mem measurableSet_Ioi] with t ht htime
    filter_upwards [ht,ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx hxD
    exact hx.trans (hqProfileEq (x,t) ⟨hxD,htime⟩).symm
  have hqLocal : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U q := by
    refine ⟨hqMeas,?_⟩
    intro E hE b T hbT hc hs
    have hbE := cutoff_spatial_bounded hE hbT hc
    have henergy := hQGradCoherent.2 E hE b T hbT hc hs
    obtain ⟨z,hz,hzs⟩ :=
      Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hE hbE henergy
    have hvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict E]
          fun x => q (x,t) := by
      filter_upwards [hzs] with t ht
      exact ht.1
    exact ⟨z,hz,hvalue⟩
  have hGavgCoherent :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U q Gavg := by
    refine ⟨hGavgMem.aestronglyMeasurable,?_⟩
    intro E hE b T hbT hc hs
    by_cases hEempty : E = ∅
    · subst E
      exact Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p b T q Gavg
    · have hEne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hEempty
      have hclosure : closure (spaceTimeCylinder E b T) = closure E ×ˢ Icc b T := by
        rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
      have hbottomb : d.bottom < b := by
        obtain ⟨x,hx⟩ := hEne
        have hpoint : (x,b) ∈ closure (spaceTimeCylinder E b T) := by
          rw [hclosure]
          exact ⟨subset_closure hx, left_mem_Icc.mpr hbT.le⟩
        exact (hs hpoint).2
      have htimeSub : Ioo b T ⊆ Ioi d.bottom := fun _ ht => hbottomb.trans ht.1
      have hED : E ⊆ D := by
        intro x hx
        have hpoint : (x,b) ∈ closure (spaceTimeCylinder E b T) := by
          rw [hclosure]
          exact ⟨subset_closure hx,left_mem_Icc.mpr hbT.le⟩
        exact (hs hpoint).1
      have hgradLocal := hgrad.filter_mono
        (ae_mono (Measure.restrict_mono_set volume htimeSub))
      have hGLocal := hGsection.filter_mono
        (ae_mono (Measure.restrict_mono_set volume htimeSub))
      have hμcyl : Equation.LocalEnergy.Weak.cylinderMeasure E b T ≤ volume.restrict U := by
        rw [Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        apply Measure.restrict_mono
        · intro z hz
          exact hs (subset_closure hz)
        · exact le_rfl
      have henergy := hQGradCoherent.2 E hE b T hbT hc hs
      have hGmemLocal : MemLp Gavg p.q (Equation.LocalEnergy.Weak.cylinderMeasure E b T) :=
        hGavgMem.mono_measure hμcyl
      have hweak : ∀ᵐ t ∂volume.restrict (Ioo b T),
          FunctionSpaces.HasWeakGradientOn E (fun x => q (x,t))
            (fun x i => Gavg (x,t) i) := by
        filter_upwards [hgradLocal,hGLocal,ae_restrict_mem measurableSet_Ioo] with t htGrad htG ht
        have hvalue : (fun x => qProfile (x,t)) =ᵐ[volume.restrict D]
            fun x => q (x,t) := by
          filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
          exact (hqProfileEq (x,t) ⟨hx,hbottomb.trans ht.1⟩).symm
        have hgradient (i : Fin n) :
            (fun x => ((w t).val.snd x).ofLp i) =ᵐ[volume.restrict D]
              fun x => Gavg (x,t) i := by
          filter_upwards [htG] with x hx
          exact congrArg (fun v : HilbertVec n => v.ofLp i) hx
        have hweakD := FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
          hvalue hgradient htGrad
        exact FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hED hweakD
      exact ⟨henergy.value_memLp,hGmemLocal,hweak⟩
  obtain ⟨GcanQ,_hGcanQMeas,_hGcanQEnergy,_hGcanQPair,huniqQ⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU q hqLocal
  have hGavgEqQGrad : Gavg =ᵐ[volume.restrict U] QGrad := by
    exact (huniqQ Gavg hGavgCoherent.1 hGavgCoherent.2).1.symm.trans
      (huniqQ QGrad hQGradCoherent.1 hQGradCoherent.2).1
  have hQGradEqHbar : QGrad =ᵐ[volume.restrict U] Hbar := by
    filter_upwards [hHOneEqJOne,hHLambdaEqJLambda] with z hz1 hzL
    dsimp [QGrad,Hbar]
    rw [hz1,hzL]
  have hGavgEqHbar : Gavg =ᵐ[volume.restrict U] Hbar :=
    hGavgEqQGrad.trans hQGradEqHbar

  have hAdmiss := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_average_admissibility hn p hp d lambda τ
    hlambda hτ θ hθ lo hi s T hInterior hst hK
  have hFcont : ContinuousOn F U := by
    change ContinuousOn (fun z => θ z.2 * avg z) U
    exact hAdmiss.2.1
  have hQopen : IsOpen Q := d.domain.geometry.1.prod isOpen_Ioo
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hQbounded : Bornology.IsBounded Q :=
    d.domain.geometry.2.2.1.prod (Metric.isBounded_Ioo a c)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hQU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1, hba.trans hz.2.1⟩
  have hQprod : volume.restrict Q =
      (volume.restrict D).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQle : volume.restrict Q ≤ volume.restrict U :=
    Measure.restrict_mono hQU le_rfl
  have hFmeas : AEStronglyMeasurable F (volume.restrict Q) :=
    (hFcont.mono hQU).aestronglyMeasurable hQmeas
  have hqMeasProd : AEStronglyMeasurable q
      ((volume.restrict D).prod (volume.restrict (Ioi d.bottom))) := by
    have hmeasure : (volume.restrict D).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict U := by
      change (volume.restrict D).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict (D ×ˢ Ioi d.bottom)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hqMeas
  have hqSections := hqMeasProd.prodMk_left
  let avgExt : Space n × ℝ → ℝ := U.piecewise avg (fun _ => 0)
  have havgExtMeas : Measurable avgExt :=
    hAdmiss.1.measurable_piecewise continuousOn_const hU.measurableSet
  have havgBoundSet : MeasurableSet {z : Space n × ℝ |
      -lambda ≤ avgExt z ∧ avgExt z ≤ lambda} := by
    exact (measurableSet_le measurable_const havgExtMeas).inter
      (measurableSet_le havgExtMeas measurable_const)
  have havgBoundProd : ∀ᵐ z ∂((volume.restrict D).prod
      (volume.restrict (Ioo a c))), -lambda ≤ avgExt z ∧ avgExt z ≤ lambda := by
    apply (Measure.ae_prod_iff_ae_ae havgBoundSet).2
    filter_upwards [hqSections,
      ae_restrict_mem d.domain.geometry.1.measurableSet] with x hxmeas hxD
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htbottom : d.bottom < t := hba.trans ht.1
    have hbound (s₀ : ℝ) (hs₀ : s₀ ∈ Ioi d.bottom) :
        |q (x,s₀)| ≤ lambda := hqBound (x,s₀) ⟨hxD,hs₀⟩
    have havg := PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le
      hτ hxmeas hbound htbottom
    have hext : avgExt (x,t) = avg (x,t) := by
      change (if (x,t) ∈ U then avg (x,t) else 0) = avg (x,t)
      have hu : (x,t) ∈ U := ⟨hxD,htbottom⟩
      simp [hu]
    simpa [hext] using abs_le.mp havg
  have hQmem : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo a c))),
      z ∈ Q := by
    rw [← hQprod]
    exact ae_restrict_mem hQmeas
  have havgBound : ∀ᵐ z ∂volume.restrict Q, |avg z| ≤ lambda := by
    rw [hQprod]
    filter_upwards [havgBoundProd,hQmem] with z hz hzQ
    have hz' : z ∈ Q := hzQ
    have hext : avgExt z = avg z := by
      change (if z ∈ U then avg z else 0) = avg z
      have hu : z ∈ U := ⟨hz'.1,hba.trans hz'.2.1⟩
      simp [hu]
    exact abs_le.mpr (by simpa [hext] using hz)
  obtain ⟨Cθ,hCθ⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  obtain ⟨Cθ',hCθ'⟩ :=
    (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
      hcθ.deriv.norm
  let Kθ := max Cθ 0
  let Kθ' := max Cθ' 0
  have hKθ0 : 0 ≤ Kθ := le_max_right _ _
  have hKθ'0 : 0 ≤ Kθ' := le_max_right _ _
  have hθbound (t : ℝ) : ‖θ t‖ ≤ Kθ :=
    (hCθ (Set.mem_range_self t)).trans (le_max_left _ _)
  have hθ'derivbound (t : ℝ) : ‖deriv θ t‖ ≤ Kθ' :=
    (hCθ' (Set.mem_range_self t)).trans (le_max_left _ _)
  have hθtop : MemLp (fun z : Space n × ℝ => θ z.2) ∞
      (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable
      Kθ (Eventually.of_forall fun z => hθbound z.2)
  let MF : ℝ := Kθ * lambda
  let ML : ℝ := Kθ' * lambda + Kθ * (2 * lambda / τ)
  have hMF0 : 0 ≤ MF := mul_nonneg hKθ0 hlambda.1.le
  have hML0 : 0 ≤ ML := by
    dsimp [ML]
    exact add_nonneg (mul_nonneg hKθ'0 hlambda.1.le)
      (mul_nonneg hKθ0 (div_nonneg (mul_nonneg (by norm_num) hlambda.1.le) hτ.le))
  have hFbound : ∀ᵐ z ∂volume.restrict Q, |F z| ≤ MF := by
    filter_upwards [havgBound, ae_restrict_mem hQmeas] with z havg hz
    change |θ z.2 * avg z| ≤ Kθ * lambda
    rw [abs_mul]
    have hθabs : |θ z.2| ≤ Kθ := by
      simpa only [Real.norm_eq_abs] using hθbound z.2
    exact mul_le_mul hθabs havg (abs_nonneg _) hKθ0
  have hLbound : ∀ᵐ z ∂volume.restrict Q, |L z| ≤ ML := by
    filter_upwards [havgBound, ae_restrict_mem hQmeas] with z havg hz
    have hq : |q z| ≤ lambda := hqBound z ⟨hz.1,hba.trans hz.2.1⟩
    have hθ'abs : |deriv θ z.2| ≤ Kθ' := by
      simpa only [Real.norm_eq_abs] using hθ'derivbound z.2
    have hθabs : |θ z.2| ≤ Kθ := by
      simpa only [Real.norm_eq_abs] using hθbound z.2
    have hdiff : |(avg z - q z) / τ| ≤ 2 * lambda / τ := by
      rw [abs_div, abs_of_pos hτ]
      have hsub : |avg z - q z| ≤ 2 * lambda := by
        calc
          |avg z - q z| ≤ |avg z| + |q z| := abs_sub _ _
          _ ≤ lambda + lambda := add_le_add havg hq
          _ = 2 * lambda := by ring
      exact (div_le_div_of_nonneg_right hsub hτ.le)
    calc
      |L z| ≤ |deriv θ z.2| * |avg z| + |θ z.2| * |(avg z-q z)/τ| := by
        change |deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)| ≤ _
        calc
          _ ≤ |deriv θ z.2 * avg z| + |θ z.2 * ((avg z-q z)/τ)| := abs_add_le _ _
          _ = _ := by
            rw [show |deriv θ z.2 * avg z| =
              |deriv θ z.2| * |avg z| by exact abs_mul _ _,
              show |θ z.2 * ((avg z-q z)/τ)| =
                |θ z.2| * |(avg z-q z)/τ| by exact abs_mul _ _]
      _ ≤ ML := by
        dsimp [ML]
        gcongr
  have hF : MemLp F p.q (volume.restrict Q) :=
    MemLp.of_bound hFmeas MF (hFbound.mono fun z hz => by
      simpa only [Real.norm_eq_abs] using hz)
  have havgMeasQ : AEStronglyMeasurable avg (volume.restrict Q) :=
    (hAdmiss.1.mono hQU).aestronglyMeasurable hQmeas
  have hqMeasQ : AEStronglyMeasurable q (volume.restrict Q) :=
    hqMeas.mono_measure hQle
  have hthetaMeas : AEStronglyMeasurable (fun z : Space n × ℝ => θ z.2)
      (volume.restrict Q) :=
    (hθ.continuous.comp continuous_snd).aestronglyMeasurable
  have hthetaDerivMeas : AEStronglyMeasurable
      (fun z : Space n × ℝ => deriv θ z.2) (volume.restrict Q) :=
    ((hθ.continuous_deriv (by norm_num)).comp continuous_snd).aestronglyMeasurable
  have hLmeas : AEStronglyMeasurable L (volume.restrict Q) := by
    change AEStronglyMeasurable (fun z => deriv θ z.2 * avg z +
      θ z.2 * ((avg z-q z)/τ)) (volume.restrict Q)
    have hdiffMeas : AEStronglyMeasurable
        (fun z => (avg z-q z)/τ) (volume.restrict Q) := by
      convert (havgMeasQ.sub hqMeasQ).const_mul τ⁻¹ using 1
      ext z
      rw [div_eq_mul_inv]
      exact mul_comm _ _
    exact (hthetaDerivMeas.mul havgMeasQ).add (hthetaMeas.mul hdiffMeas)
  have hL : MemLp L 2 (volume.restrict Q) :=
    MemLp.of_bound hLmeas ML (hLbound.mono fun z hz => by
      simpa only [Real.norm_eq_abs] using hz)
  have hF2 : MemLp F 2 (volume.restrict Q) :=
    MemLp.of_bound hFmeas MF (hFbound.mono fun z hz => by
      simpa only [Real.norm_eq_abs] using hz)
  have hHOnePower : Integrable (fun z => ‖HOne z‖ ^ p.val)
      (volume.restrict U) := by
    have hh := hHOneMem.norm_rpow p.q_ne_zero p.q_lt_top.ne
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
  have hHLambdaPower : Integrable (fun z => ‖HLambda z‖ ^ p.val)
      (volume.restrict U) := by
    have hh := hHLambdaMem.norm_rpow p.q_ne_zero p.q_lt_top.ne
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
  have hHOneMemProduct : MemLp HOne p.q
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa only [U, GeneralReference.continuation] using hHOneMem
  have hHLambdaMemProduct : MemLp HLambda p.q
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa only [U, GeneralReference.continuation] using hHLambdaMem
  have hForwardHOne := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab
    p D d.domain.geometry.1.measurableSet d.bottom a c τ hba hτ HOne hHOneMemProduct
  have hForwardHLambda := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab
    p D d.domain.geometry.1.measurableSet d.bottom a c τ hba hτ HLambda hHLambdaMemProduct
  have hG : MemLp G p.q (volume.restrict Q) := by
    change MemLp (fun z => θ z.2 •
      (lambda • (∫ s₀ in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-s₀)/τ)) • HOne (z.1,s₀)) -
        ∫ s₀ in Ioi z.2,
          (τ⁻¹ * Real.exp ((z.2-s₀)/τ)) • HLambda (z.1,s₀))) p.q
      (volume.restrict Q)
    exact (((hForwardHOne.const_smul lambda).sub hForwardHLambda).smul hθtop)
  obtain ⟨α,β,haα,hαβ,hβc,hθoutside⟩ :=
    PParabolic.Capacity.Internal.Necessity.cutoff_exists_interior_time_support
      (n := n) a c hac θ hcθ hsθ (fun _ : Space n × ℝ => (1 : ℝ))
  have hθzero : ∀ t, t ∉ Icc α β → θ t = 0 := by
    intro t ht
    have h := hθoutside (0,t) ht
    simpa only [mul_one] using h
  have hθsupport : tsupport θ ⊆ Icc α β := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    exact (Function.mem_support.mp ht) (hθzero t hnot)
  have hderivsupport : tsupport (deriv θ) ⊆ Icc α β := by
    change tsupport (fun t => fderiv ℝ θ t (1 : ℝ)) ⊆ Icc α β
    exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := θ) (v := (1 : ℝ))).trans
      hθsupport
  have hvanish : ∀ x ∈ D, ∀ t, t ∉ Icc α β →
      F (x,t) = 0 ∧ G (x,t) = 0 ∧ L (x,t) = 0 := by
    intro x hx t ht
    have hθ0 := hθzero t ht
    have hdθ0 : deriv θ t = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => ht (hderivsupport h)
    simp [F,G,L,hθ0,hdθ0]
  have hHOnePowerProduct : Integrable (fun z => ‖HOne z‖ ^ p.val)
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa only [U, GeneralReference.continuation] using hHOnePower
  have hHLambdaPowerProduct : Integrable (fun z => ‖HLambda z‖ ^ p.val)
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa only [U, GeneralReference.continuation] using hHLambdaPower
  have hHOneMeasProduct : AEStronglyMeasurable HOne
      (volume.restrict (D ×ˢ Ioi d.bottom)) := hHOneMemProduct.aestronglyMeasurable
  have hHLambdaMeasProduct : AEStronglyMeasurable HLambda
      (volume.restrict (D ×ˢ Ioi d.bottom)) := hHLambdaMemProduct.aestronglyMeasurable
  have hGavgEqHbarProduct : Gavg =ᵐ[(volume.restrict D).prod
      (volume.restrict (Ioi d.bottom))] Hbar := by
    have hmeasure : (volume.restrict D).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict U := by
      change (volume.restrict D).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict (D ×ˢ Ioi d.bottom)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hGavgEqHbar
  have hGavgEqHbarSections := Measure.ae_ae_of_ae_prod hGavgEqHbarProduct
  have htime : ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, F z * Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in Q, L z * φ z) := by
    intro φ hφ hcφ hsφ
    have hweighted : ∀ᵐ x ∂volume.restrict D,
        IntegrableOn (fun s₀ => q (x,s₀) * Real.exp (-s₀/τ)) (Ioi d.bottom) := by
      filter_upwards [hqSections,
        ae_restrict_mem d.domain.geometry.1.measurableSet] with x hxmeas hxD
      have hbq : ∀ s₀ ∈ Ioi d.bottom, |q (x,s₀)| ≤ lambda := by
        intro s₀ hs₀
        exact hqBound (x,s₀) ⟨hxD,hs₀⟩
      exact PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded
        hτ hxmeas hbq
    simpa [F,L] using
      (PParabolic.Capacity.Internal.Necessity.forward_exponential_cutoff_spacetime_parts
        D d.bottom a c τ hτ hba hac q hweighted θ hθ φ hφ hcφ hsφ hF2 hL)
  have hSlices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ w : FunctionSpaces.W10pFunction D p.q,
        (fun x => F (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict D]
          (fun x => HilbertVec.ofVec (w.grad x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htbottom : d.bottom < t := hba.trans ht.1
    obtain ⟨_hqweight,_hGweight,W,_hW,_hWval,_hWgrad,
      hWvalAE,hWgradAE,_hWweak⟩ := havgProfile.1 t htbottom
    have havgEq (x : Space n) (hx : x ∈ D) :
        avg (x,t) = τ⁻¹ * ∫ s₀ in Ioi t,
          qProfile (x,s₀) * Real.exp ((t-s₀)/τ) := by
      unfold avg
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s₀ hs₀
      have hqeq := hqProfileEq (x,s₀) ⟨hx,htbottom.trans hs₀⟩
      simpa [qProfile] using congrArg (fun r : ℝ => r * Real.exp ((t-s₀)/τ)) hqeq
    have hWvalAvg : (W.val.fst : Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => avg (x,t) := by
      filter_upwards [hWvalAE,
        ae_restrict_mem d.domain.geometry.1.measurableSet] with x hWval hx
      exact hWval.trans (havgEq x hx).symm
    have hGavgEqAt (ht : d.bottom < t) :
        ∀ᵐ x ∂volume.restrict D, ∀ᵐ s₀ ∂volume.restrict (Ioi t),
          Gavg (x,s₀) = Hbar (x,s₀) := by
      have hsub : Ioi t ⊆ Ioi d.bottom := fun _ hs₀ => ht.trans hs₀
      filter_upwards [hGavgEqHbarSections] with x hx
      exact hx.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hsub))
    have hGavgIntegralEq (ht : d.bottom < t) :
        ∀ᵐ x ∂volume.restrict D,
          (∫ s₀ in Ioi t, (τ⁻¹ * Real.exp ((t-s₀)/τ)) • Gavg (x,s₀)) =
            ∫ s₀ in Ioi t, (τ⁻¹ * Real.exp ((t-s₀)/τ)) • Hbar (x,s₀) := by
      filter_upwards [hGavgEqAt ht] with x hx
      apply integral_congr_ae
      filter_upwards [hx] with s₀ hs₀
      exact congrArg (fun v : HilbertVec n =>
        (τ⁻¹ * Real.exp ((t-s₀)/τ)) • v) hs₀
    have hHOneWeighted :=
      PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable
        p D d.domain.geometry.2.2.1 d.bottom HOne hHOneMeasProduct
        hHOnePowerProduct hτ htbottom.le
    have hHLambdaWeighted :=
      PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable
        p D d.domain.geometry.2.2.1 d.bottom HLambda hHLambdaMeasProduct
        hHLambdaPowerProduct hτ htbottom.le
    let k : ℝ → ℝ := fun s₀ => τ⁻¹ * Real.exp ((t-s₀)/τ)
    let A : Space n × ℝ → HilbertVec n := fun z => k z.2 • HOne z
    let B : Space n × ℝ → HilbertVec n := fun z => k z.2 • HLambda z
    have hlinear := PParabolic.Capacity.Internal.Necessity.integral_weighted_gradient_difference_ae
      (volume.restrict D) (volume.restrict (Ioi t)) A B lambda
      (by simpa only [A,k] using hHOneWeighted)
      (by simpa only [B,k] using hHLambdaWeighted)
    have hHbarIntegralEq : ∀ᵐ x ∂volume.restrict D,
        (∫ s₀ in Ioi t, (τ⁻¹ * Real.exp ((t-s₀)/τ)) • Hbar (x,s₀)) =
          lambda • (∫ s₀ in Ioi t,
            (τ⁻¹ * Real.exp ((t-s₀)/τ)) • HOne (x,s₀)) -
          ∫ s₀ in Ioi t,
            (τ⁻¹ * Real.exp ((t-s₀)/τ)) • HLambda (x,s₀) := by
      filter_upwards [hlinear] with x hx
      calc
        _ = ∫ s₀ in Ioi t, lambda • (k s₀ • HOne (x,s₀)) -
            k s₀ • HLambda (x,s₀) := by
          apply integral_congr_ae
          filter_upwards with s₀
          simp only [Hbar, k]
          module
        _ = _ := by simpa only [A, B, k] using hx
    obtain ⟨w,hwval,hwgrad⟩ := (θ t • W).property
    refine ⟨w, ?_, ?_⟩
    · have hsmul := Lp.coeFn_smul (θ t) W.val.fst
      filter_upwards [hsmul,hWvalAvg,hwval] with x hsmulx hWvalx hwx
      change (θ t • W.val.fst : Lp ℝ p.q (volume.restrict D)) x = _ at hwx
      rw [hsmulx,Pi.smul_apply,hWvalx,smul_eq_mul] at hwx
      exact hwx
    · have hsmul := Lp.coeFn_smul (θ t) W.val.snd
      filter_upwards [hsmul,hWgradAE,hGavgIntegralEq htbottom,
        hHbarIntegralEq,hwgrad] with x hsmulx hWgradx hGavgx hHbarx hwx
      change (θ t • W.val.snd : Lp (HilbertVec n) p.q (volume.restrict D)) x = _ at hwx
      rw [hsmulx,Pi.smul_apply,hWgradx,hGavgx,hHbarx] at hwx
      exact hwx
  refine ⟨hHOneMem,hHLambdaMem,hJOneMem,hJLambdaMem,hFcont,hF,hG,hL,
    ⟨MF,hMF0,hFbound⟩,⟨α,β,haα,hαβ,hβc,hvanish⟩,hSlices,htime⟩



end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
