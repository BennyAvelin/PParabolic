/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization

import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRuleSource
import PParabolic.Obstacle.Reduction.OuterCompactApproximation
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceEnergy
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Equation.Weak.LocalSobolevCoherence

/-! # Height trace admissibility

Proof-specific zero-trace and finite-horizon constructions for the 
parabolic capacity comparison.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

private theorem height_mass_profile_gradient_sections
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b T : ℝ}
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => u (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (w t).val.snd =ᵐ[volume.restrict D] fun x => G (x,t) := by
  obtain ⟨z, hz, hzsec⟩ :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hDb hE
  filter_upwards [hwval, hzsec] with t hwt ⟨hzu, hzg⟩
  have hsobValue :
      (FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)).val.fst =
        (z t).val.fst := by
    apply Lp.ext
    exact hwt.trans hzu.symm
  have hsob : FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t) = z t :=
    Sobolev.value_injective p hD hsobValue
  have hgradLp : (w t).val.snd = (z t).val.snd := by
    have h := congrArg (fun q : Sobolev p hD => q.val.snd) hsob
    change (w t).val.snd = (z t).val.snd at h
    exact h
  exact (Lp.ext_iff.mp hgradLp).trans hzg

/-- If the two spatial Sobolev classes are aligned with their values and the comparison profile is nonnegative, their positive difference has zero trace and the gradient prescribed by the Sobolev truncation rule. The finite-horizon profile construction and its time regularization are separate. (manuscript, `subsec:capacity-foundations`) -/
theorem height_mass_zero_trace_admissibility_core
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (u v : Space n → ℝ) (zU zV : Sobolev p hD)
    (hzU : zU ∈ FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (hu : (zU.val.fst : Space n → ℝ) =ᵐ[volume.restrict D] u)
    (hv : (zV.val.fst : Space n → ℝ) =ᵐ[volume.restrict D] v)
    (hvnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ (zV.val.fst : Space n → ℝ) x) :
    MemSobolevZero p D (fun x => max (u x - v x) 0)
      (fun x => FunctionSpaces.SobolevTruncation.levelGradient 0
        ((zU - zV).val.fst : Space n → ℝ)
        ((zU - zV).val.snd : Space n → HilbertVec n) x) := by
  have htrunc : FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (zU - zV) ∈ FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    have h := Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace
      zV zU hvnonneg hzU
    simpa only [sub_eq_add_neg] using h
  let zTrunc : FunctionSpaces.ZeroTraceClass p hD :=
    (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv
      p hD).symm
      ⟨FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV), htrunc⟩
  have hzTrunc : FunctionSpaces.ZeroTraceClass.toSobolev p hD zTrunc =
      FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV) :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev
      p hD ⟨FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV), htrunc⟩
  have hfst : (zU - zV).val.fst = zU.val.fst - zV.val.fst := by
    rfl
  apply (FunctionSpaces.Internal.memSobolevZero_iff p hD _ _).2
  refine ⟨zTrunc, ?_, ?_⟩
  · filter_upwards [
      FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (zU - zV),
      Lp.coeFn_sub zU.val.fst zV.val.fst, hu, hv] with x hpos hsub hu' hv'
    have hclass : (zTrunc.val.fst : Space n → ℝ) x =
        (FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV)).val.fst x := by
      have hpair := congrArg (fun z : Sobolev p hD => z.val) hzTrunc
      exact congrArg (fun z : FunctionSpaces.SobolevLpPair p D => z.fst x) hpair
    calc
      (zTrunc.val.fst : Space n → ℝ) x =
          (FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV)).val.fst x := hclass
      _ = max ((zU - zV).val.fst x) 0 := hpos
      _ = max (zU.val.fst x - zV.val.fst x) 0 := by
        rw [hfst]
        exact congrArg (fun r : ℝ => max r 0) hsub
      _ = max (u x - v x) 0 := by rw [hu', hv']
  · filter_upwards [
      FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (zU - zV),
      Lp.coeFn_sub zU.val.fst zV.val.fst,
      Lp.coeFn_sub zU.val.snd zV.val.snd] with x hgrad hsubval hsubgrad
    have hclass : (zTrunc.val.snd : Space n → HilbertVec n) x =
        (FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV)).val.snd x := by
      have hpair := congrArg (fun z : Sobolev p hD => z.val) hzTrunc
      exact congrArg (fun z : FunctionSpaces.SobolevLpPair p D => z.snd x) hpair
    calc
      (zTrunc.val.snd : Space n → HilbertVec n) x =
          (FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU - zV)).val.snd x := hclass
      _ = FunctionSpaces.SobolevTruncation.levelGradient 0
          ((zU - zV).val.fst : Space n → ℝ)
          ((zU - zV).val.snd : Space n → HilbertVec n) x := hgrad

/-- Retain one compactly separated smooth family throughout. Pair each member with its real balayage and actual obstacle Riesz measure. (manuscript, `subsec:capacity-foundations`) -/
theorem height_mass_zero_trace_admissibility_fixed_outer_family
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∃ (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (N : Set (Space n × ℝ)),
      IsCompact N ∧
      N ⊆ GeneralReference.continuation d.domain d.bottom ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j).function ∧
        HasCompactSupport (ψ j).function ∧ tsupport (ψ j).function ⊆ N ∧
        d.compactSet ⊆ interior {z | (ψ j).function z = d.height} ∧
        ∀ z, 0 ≤ (ψ j).function z ∧ (ψ j).function z ≤ d.height) ∧
      (∀ j, d.compactSet ⊆ tsupport (ψ j).function) ∧
      (∀ z, Antitone (fun j => (ψ j).function z)) ∧
      (∀ j, tsupport (ψ (j + 1)).function ⊆ tsupport (ψ j).function) ∧
      (∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in Filter.atTop, tsupport (ψ j).function ⊆ O) ∧
      (∀ z, Filter.Tendsto (fun j => (ψ j).function z) Filter.atTop
        (𝓝 (d.height * Set.indicator d.compactSet (fun _ => (1 : ℝ)) z))) ∧
      ∀ j, ∃ v : Space n × ℝ → ℝ,
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
            (ψ j) z) ∧
        IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) v ∧
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          z.val ∈ interior {y | (ψ j).function y = d.height} →
            v z.val = d.height) ∧
        GeneralReference.HasZeroReferenceValues p d.domain d.bottom v ∧
        GeneralReference.IsPotentialRieszMeasure p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.balayage p d.domain d.bottom (ψ j))
          (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) ∧
        IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) v
          (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) := by
  classical
  obtain ⟨φ, N, hN, hNU, hfamily, hKsupport, hanti, hnested, hnear, hlimit⟩ :=
    PParabolic.GeneralReference.exists_smooth_outer_obstacles hn p hp d
  let ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom := fun j =>
    { function := φ j
      nonneg := fun z => (hfamily j).2.2.2.2 z |>.1
      bounded := by
        refine ⟨d.height, ?_⟩
        rintro y ⟨z, rfl⟩
        exact (hfamily j).2.2.2.2 z |>.2
      compactSupport := (hfamily j).2.1
      support_subset := ((hfamily j).2.2.1).trans hNU }
  refine ⟨ψ, N, hN, hNU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [ψ] using (hfamily j).1
    · simpa [ψ] using (hfamily j).2.1
    · simpa [ψ] using (hfamily j).2.2.1
    · simpa [ψ] using (hfamily j).2.2.2.1
    · simpa [ψ] using (hfamily j).2.2.2.2
  · simpa [ψ] using hKsupport
  · intro z
    simpa [ψ] using hanti z
  · intro j
    simpa [ψ] using hnested j
  · intro O hO hKO
    filter_upwards [hnear O hO hKO] with j hj
    simpa [ψ] using hj
  · intro z
    simpa [ψ] using hlimit z
  intro j
  obtain ⟨v, hv, _hsuper, hweak, hnonneg, hbound, hzero, _hstrip, _hoffSupport⟩ :=
    balayage_properties hn p hp d.domain d.bottom (ψ j)
  have hpotential : GeneralReference.IsPotentialRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom)
      (GeneralReference.balayage p d.domain d.bottom (ψ j))
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) :=
    (GeneralReference.obstacleMeasure_characterization hn p hp d.domain d.bottom (ψ j)
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))).2 rfl
  have hvbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val ∧ v z.val ≤ d.height := by
    intro z
    exact ⟨hnonneg z.val z.property,
      hbound d.height (fun y => (hfamily j).2.2.2.2 y |>.2) z.val z.property⟩
  let U := GeneralReference.continuation d.domain d.bottom
  have hUopen : IsOpen U := d.domain.geometry.1.prod isOpen_Ioi
  have hredLower : ∀ y ∈ U,
      ((ψ j).function y : EReal) ≤
        Supersolutions.Comparison.pointwiseReduction p U (ψ j).function y := by
    intro y hy
    dsimp [Supersolutions.Comparison.pointwiseReduction]
    apply le_iInf
    intro w
    exact w.property.2 y hy |>.2
  have hψLower : ∀ z : U,
      ((ψ j).function z.val : EReal) ≤ GeneralReference.balayage p d.domain d.bottom (ψ j) z := by
    intro z
    have hψlsc : LowerSemicontinuousOn (fun z => ((ψ j).function z : EReal)) U :=
      (continuous_coe_real_ereal.comp_continuousOn
        ((hfamily j).1.continuous.continuousOn)).lowerSemicontinuousOn
    exact (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hUopen
      (Supersolutions.Comparison.pointwiseReduction p U (ψ j).function)).2.2
        (fun y => ((ψ j).function y : EReal)) hψlsc hredLower z.val z.property
  have hplateauValue : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ interior {y | (ψ j).function y = d.height} →
        v z.val = d.height := by
    intro z hz
    have hψ : (ψ j).function z.val = d.height := by
      have hmem := interior_subset hz
      change (ψ j).function z.val = d.height at hmem
      exact hmem
    have hlow : (ψ j).function z.val ≤ v z.val := by
      apply EReal.coe_le_coe_iff.mp
      calc
        ((ψ j).function z.val : EReal) ≤
            GeneralReference.balayage p d.domain d.bottom (ψ j) z := hψLower z
        _ = (v z.val : EReal) := (hv z).symm
    exact le_antisymm (hvbound z).2 (by rw [← hψ]; exact hlow)
  refine ⟨v, hv, hweak, hvbound, hplateauValue, hzero, hpotential, ?_⟩
  rcases hpotential with ⟨hU, v₀, hv₀, hRiesz⟩
  have hvEq : EqOn v₀ v (GeneralReference.continuation d.domain d.bottom) := by
    intro z hz
    apply EReal.coe_injective
    exact (hv₀ ⟨z, hz⟩).trans (hv ⟨z, hz⟩).symm
  exact PParabolic.IsRieszMeasure.congr_on p
    (GeneralReference.continuation d.domain d.bottom) hU v₀ v hvEq
    (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) hRiesz

/-- A compact common outer support lies below one finite time horizon in the
continuation. This fixes the terminal support window for every member of the
family. -/
theorem height_mass_zero_trace_admissibility_outer_support_finite_horizon
    {n : ℕ} (d : GeneralReference.CapacityDatum n)
    (N : Set (Space n × ℝ)) (hN : IsCompact N)
    (hNU : N ⊆ GeneralReference.continuation d.domain d.bottom) :
    ∃ T : ℝ, d.bottom < T ∧
      N ⊆ d.domain.carrier ×ˢ Ioo d.bottom T := by
  obtain ⟨T₀, hT₀⟩ := (hN.image continuous_snd).bddAbove
  refine ⟨max d.bottom T₀ + 1, ?_, ?_⟩
  · linarith [le_max_left d.bottom T₀]
  · intro z hz
    have hzU := hNU hz
    have hzt : z.2 ≤ T₀ := hT₀ (Set.mem_image_of_mem Prod.snd hz)
    refine ⟨hzU.1, hzU.2, ?_⟩
    linarith [le_max_right d.bottom T₀]

/-- The single smooth outer-obstacle family has one common finite terminal
horizon containing its compact support bound. This packages the fixed family
and the horizon needed in the height comparison. -/
theorem height_mass_zero_trace_admissibility_fixed_outer_family_horizon
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∃ (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (N : Set (Space n × ℝ)) (T : ℝ),
      IsCompact N ∧
      N ⊆ GeneralReference.continuation d.domain d.bottom ∧
      N ⊆ d.domain.carrier ×ˢ Ioo d.bottom T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j).function ∧
        HasCompactSupport (ψ j).function ∧ tsupport (ψ j).function ⊆ N ∧
        d.compactSet ⊆ interior {z | (ψ j).function z = d.height} ∧
        ∀ z, 0 ≤ (ψ j).function z ∧ (ψ j).function z ≤ d.height) ∧
      (∀ j, d.compactSet ⊆ tsupport (ψ j).function) ∧
      (∀ z, Antitone (fun j => (ψ j).function z)) ∧
      (∀ j, tsupport (ψ (j + 1)).function ⊆ tsupport (ψ j).function) ∧
      (∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in Filter.atTop, tsupport (ψ j).function ⊆ O) ∧
      (∀ z, Filter.Tendsto (fun j => (ψ j).function z) Filter.atTop
        (𝓝 (d.height * Set.indicator d.compactSet (fun _ => (1 : ℝ)) z))) ∧
      ∀ j, ∃ v : Space n × ℝ → ℝ,
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
            (ψ j) z) ∧
        IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) v ∧
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          z.val ∈ interior {y | (ψ j).function y = d.height} →
            v z.val = d.height) ∧
        GeneralReference.HasZeroReferenceValues p d.domain d.bottom v ∧
        GeneralReference.IsPotentialRieszMeasure p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.balayage p d.domain d.bottom (ψ j))
          (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) ∧
        IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) v
          (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) := by
  rcases height_mass_zero_trace_admissibility_fixed_outer_family hn p hp d with
    ⟨ψ, N, hN, hNU, hobs, hcarrier, hanti, hnested, hnear, hlimit, hrealizes⟩
  obtain ⟨T, hbT, hNT⟩ :=
    height_mass_zero_trace_admissibility_outer_support_finite_horizon d N hN hNU
  exact ⟨ψ, N, T, hN, hNU, hNT, hobs, hcarrier, hanti, hnested, hnear,
    hlimit, hrealizes⟩

/-- Finite-horizon slice truncation for. The actual source and obstacle zero-trace
profiles are kept; on almost every slice their positive difference has the
Sobolev zero trace and the literal truncation gradient. -/
theorem height_mass_zero_trace_admissibility_finite_horizon_slices
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u v : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d)
    (hVweak : IsWeakSupersolution p
      (GeneralReference.continuation d.domain d.bottom) v)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (hVRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom) v μ)
    (hvzero : GeneralReference.HasZeroReferenceValues p d.domain d.bottom v)
    (hvnonneg : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val)
    {T : ℝ} (hT : d.bottom < T) :
    ∃ (wU wV : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1),
      MemLp wU p.q (volume.restrict (Ioo d.bottom T)) ∧
      MemLp wV p.q (volume.restrict (Ioo d.bottom T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((wU t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure d.domain.carrier] fun x => u (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((wV t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure d.domain.carrier] fun x => v (x,t)) ∧
      (∃ Gsrc Gobs : Space n × ℝ → HilbertVec n,
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (GeneralReference.continuation d.domain d.bottom) u Gsrc ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (GeneralReference.continuation d.domain d.bottom) v Gobs ∧
        Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier d.bottom T u Gsrc ∧
        Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier d.bottom T v Gobs ∧
        (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          (wU t).val.snd =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            fun x => Gsrc (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          (wV t).val.snd =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            fun x => Gobs (x,t))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        let zU := FunctionSpaces.ZeroTraceClass.toSobolev p
          d.domain.geometry.1 (wU t)
        let zV := FunctionSpaces.ZeroTraceClass.toSobolev p
          d.domain.geometry.1 (wV t)
        MemSobolevZero p d.domain.carrier
          (fun x => max (u (x,t) - v (x,t)) 0)
          (fun x => FunctionSpaces.SobolevTruncation.levelGradient 0
            ((zU - zV).val.fst : Space n → ℝ)
            ((zU - zV).val.snd : Space n → HilbertVec n) x)) := by
  have hAorig := hA
  rcases hA with ⟨_hνloc, _hνreg, _hsupport, _hbound, _hlocal,
    _G, _hG, _htests, _htrace, hprofiles⟩
  obtain ⟨Gsrc, hGsrc, hEnergySrc⟩ :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.hasEnergyOn_finite_horizon_of_source_profiles hn p hp d ν u hAorig
  have hEsrc : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T u Gsrc := hEnergySrc T hT
  obtain ⟨wU, hwU, hUval⟩ := hprofiles T hT
  rcases hvzero with ⟨hVmeas, ⟨wV, hwV, hVval⟩, _haverage⟩
  rcases hVweak with ⟨hVlocal, _hVgradient⟩
  rcases hVRiesz with ⟨_hμlocal, _hμregular, Gobs, hGobs, _hμtests⟩
  have hsubset : Ioo d.bottom T ⊆ Ioi d.bottom := fun _ ht => ht.1
  have hmeasure : volume.restrict (Ioo d.bottom T) ≤
      volume.restrict (Ioi d.bottom) := Measure.restrict_mono hsubset le_rfl
  have hwVT : MemLp wV p.q (volume.restrict (Ioo d.bottom T)) :=
    hwV.mono_measure hmeasure
  have hVvalT : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ((wV t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => v (x,t) :=
    hVval.filter_mono (ae_mono hmeasure)
  let D := d.domain.carrier
  let Q := PParabolic.spaceTimeCylinder D d.bottom T
  let Ω := GeneralReference.continuation d.domain d.bottom
  have hQΩ : Q ⊆ Ω := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T =
      volume.restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hVmeasQ : AEStronglyMeasurable v (volume.restrict Q) :=
    hVmeas.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hVmeasCylinder : AEStronglyMeasurable v
      (Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T) := hμ.symm ▸ hVmeasQ
  have hVlocalQ : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v := by
    refine ⟨hVmeasQ, ?_⟩
    intro E hEopen s t hst hcompact hsub
    exact hVlocal.2 E hEopen s t hst hcompact (hsub.trans hQΩ)
  have hVnonnegT : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ∀ᵐ x ∂FunctionSpaces.spatialMeasure d.domain.carrier,
        0 ≤ ((wV t).val.fst : Space n → ℝ) x := by
    filter_upwards [hVvalT, ae_restrict_mem measurableSet_Ioo] with t hvalue ht
    filter_upwards [hvalue, ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx hxD
    have hv := hvnonneg ⟨(x,t), ⟨hxD, ht.1⟩⟩
    rw [hx]
    exact hv
  let E := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p d.domain.geometry.1
  let zU (t : ℝ) := FunctionSpaces.ZeroTraceClass.toSobolev p
    d.domain.geometry.1 (wU t)
  let zV (t : ℝ) := FunctionSpaces.ZeroTraceClass.toSobolev p
    d.domain.geometry.1 (wV t)
  have hzV : MemLp zV p.q (volume.restrict (Ioo d.bottom T)) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p d.domain.geometry.1).toContinuousLinearMap.comp_memLp' hwVT
  have hVvalueSob : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ((zV t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => v (x,t) := by
    filter_upwards [hVvalT] with t ht
    have hval : (zV t).val.fst = (wV t).val.fst := rfl
    rw [hval]
    exact ht
  have hVprofile : ∃ z : ℝ → Sobolev p d.domain.geometry.1,
      MemLp z p.q (volume.restrict (Ioo d.bottom T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[
          volume.restrict d.domain.carrier] fun x => v (x,t) :=
    ⟨zV, hzV, hVvalueSob⟩
  obtain ⟨G₀, hE₀⟩ :=
    (Equation.Internal.SobolevFoundations.local_profile_iff_energy p
      d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom T v hVmeasCylinder).mp hVprofile
  have hG₀Q := Equation.LocalEnergy.Weak.HasEnergyOn.hasCoherentSpatialGradient
    p D d.bottom T v G₀ hE₀
  have hGobsQ : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gobs := by
    refine ⟨hGobs.1.mono_measure (Measure.restrict_mono hQΩ le_rfl), ?_⟩
    intro E hEopen s t hst hcompact hsub
    exact hGobs.2 E hEopen s t hst hcompact (hsub.trans hQΩ)
  obtain ⟨Gstar, hGstarMeas, hGstarEnergy, hGstarPair, hGunique⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p (d.domain.geometry.1.prod isOpen_Ioo) v hVlocalQ
  have hG₀obs : G₀ =ᵐ[volume.restrict Q] Gobs :=
    (hGunique G₀ hG₀Q.1 hG₀Q.2).1.symm.trans
      (hGunique Gobs hGobsQ.1 hGobsQ.2).1
  have hG₀obsCylinder : G₀ =ᵐ[
      Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T] Gobs := by
    rw [hμ]
    exact hG₀obs
  have hEobs : Equation.LocalEnergy.Weak.HasEnergyOn p D d.bottom T v Gobs :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hE₀ EventuallyEq.rfl
      hG₀obsCylinder
  have hgradU := height_mass_profile_gradient_sections p
    d.domain.geometry.1 d.domain.geometry.2.2.1 u Gsrc hEsrc wU hUval
  have hgradV := height_mass_profile_gradient_sections p
    d.domain.geometry.1 d.domain.geometry.2.2.1 v Gobs hEobs wV hVvalT
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      MemSobolevZero p d.domain.carrier
        (fun x => max (u (x,t) - v (x,t)) 0)
        (fun x => FunctionSpaces.SobolevTruncation.levelGradient 0
          ((zU t - zV t).val.fst : Space n → ℝ)
          ((zU t - zV t).val.snd : Space n → HilbertVec n) x) := by
    filter_upwards [hUval, hVvalT, hVnonnegT] with t hUvalue hVvalue hVnonneg
    have hzU : zU t ∈ FunctionSpaces.Internal.zeroTraceSubspace p
        d.domain.geometry.1 := by
      change (zU t).val ∈ FunctionSpaces.zeroTraceGraph p d.domain.geometry.1
      exact (E (wU t)).property
    have hu : ((zU t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => u (x,t) := by
      have hval : (zU t).val.fst = (wU t).val.fst := rfl
      rw [hval]
      exact hUvalue
    have hv : ((zV t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => v (x,t) := by
      have hval : (zV t).val.fst = (wV t).val.fst := rfl
      rw [hval]
      exact hVvalue
    have hnonneg : ∀ᵐ x ∂FunctionSpaces.spatialMeasure d.domain.carrier,
        0 ≤ ((zV t).val.fst : Space n → ℝ) x := by
      have hval : (zV t).val.fst = (wV t).val.fst := rfl
      rw [hval]
      exact hVnonneg
    exact height_mass_zero_trace_admissibility_core p d.domain.geometry.1
      (fun x => u (x,t)) (fun x => v (x,t)) (zU t) (zV t)
      hzU hu hv hnonneg
  refine ⟨wU, wV, hwU, hwVT, hUval, hVvalT, ?_, ?_⟩
  · exact ⟨Gsrc, Gobs, hGsrc, hGobs, hEsrc, hEobs, hgradU, hgradV⟩
  simpa only [zU, zV] using hslice

end PParabolic.Internal.TierC.ParabolicCapacityEqSup
