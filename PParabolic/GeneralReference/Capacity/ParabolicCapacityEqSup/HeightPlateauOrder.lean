/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightTraceTestFamily
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightAlignedHorizon
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightTraceAdmissibility
import PParabolic.Equation.Weak.Testing.SignedEnergyDistribution
import PParabolic.Comparison.TimeOrder.InitialDistributionOrder
import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! # Height plateau order and shifted minimum

Proof-specific Riesz measure and plateau-order steps for the fixed-height capacity comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

private theorem height_mass_fixed_plateau_order_on_horizon
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ sourceFiniteProfileClass p d)
    (ψ : GeneralReference.ObstacleDatum d.domain d.bottom)
    (v : Space n × ℝ → ℝ)
    (_hv : ∀ z : GeneralReference.continuation d.domain d.bottom,
      (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom ψ z)
    (_hVweak : IsWeakSupersolution p
      (GeneralReference.continuation d.domain d.bottom) v)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (hVRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom) v μ)
    (hvzero : GeneralReference.HasZeroReferenceValues p d.domain d.bottom v)
    (hKplateau : d.compactSet ⊆ interior {z | ψ.function z = d.height})
    (hvplateau : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ interior {y | ψ.function y = d.height} → v z.val = d.height)
    (hvbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val ∧ v z.val ≤ d.height)
    {T : ℝ} (hT : d.bottom < T)
    (Gsrc Gobs : Space n × ℝ → HilbertVec n)
    (hsrcEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T u Gsrc)
    (hobsEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T v Gobs) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder
      d.domain.carrier d.bottom T), u z ≤ v z := by
  classical
  let D := d.domain.carrier
  let Q := PParabolic.spaceTimeCylinder D d.bottom T
  let w : Space n × ℝ → ℝ := fun z => u z - v z
  let g : Space n × ℝ → HilbertVec n := fun z => Gsrc z - Gobs z
  let A : Space n × ℝ → HilbertVec n := fun z =>
    Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z)
  have hAorig := hA
  have hVRieszOrig := hVRiesz
  rcases hA with
    ⟨hνlocal, hνregular, hνsupport, hsourceBound, _hUlocal,
      ⟨_G, _hG, _htests, htrace, _hprofiles⟩⟩
  rcases hVRiesz with ⟨hμlocal, hμregular, _GRiesz, _hGRiesz, _hμtests⟩
  letI : IsLocallyFiniteMeasure ν := hνlocal
  letI : Measure.Regular ν := hνregular
  letI : IsLocallyFiniteMeasure μ := hμlocal
  letI : Measure.Regular μ := hμregular
  let ν' : Measure (D ×ˢ Ioi d.bottom) := ν
  let μ' : Measure (D ×ˢ Ioi d.bottom) := μ
  letI : IsLocallyFiniteMeasure ν' := hνlocal
  letI : Measure.Regular ν' := hνregular
  letI : IsLocallyFiniteMeasure μ' := hμlocal
  letI : Measure.Regular μ' := hμregular
  have hAligned := height_mass_aligned_horizon p d ν u v hAorig μ
    hVRieszOrig hvzero hT Gsrc Gobs hsrcEnergy hobsEnergy
  rcases hAligned with ⟨hZT, hAmem, hidentity⟩
  have hQmeasure : Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T =
      volume.restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hQmeas : MeasurableSet Q :=
    d.domain.geometry.1.measurableSet.prod measurableSet_Ioo
  have huLp : MemLp u p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.value_memLp
  have hvLp : MemLp v p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.value_memLp
  have hgsrcLp : MemLp Gsrc p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.gradient_memLp
  have hgobsLp : MemLp Gobs p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.gradient_memLp
  have hwLp : MemLp w p.q (volume.restrict Q) := by
    dsimp [w]
    exact huLp.sub hvLp
  have hgLp : MemLp g p.q (volume.restrict Q) := by
    dsimp [g]
    exact hgsrcLp.sub hgobsLp
  have hAmemQ : MemLp A p.dual.q (volume.restrict Q) := by
    simpa only [D, Q, A, PParabolic.spaceTimeCylinder] using hAmem
  have hZTQ : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D] s.toFun ∧
        (fun x => g (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.grad x) := by
    simpa only [D, Q, w, g, PParabolic.spaceTimeCylinder] using hZT
  have huMeas : AEStronglyMeasurable u (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.value_memLp.aestronglyMeasurable
  have hvMeas : AEStronglyMeasurable v (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.value_memLp.aestronglyMeasurable
  have huTop : MemLp u ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound huMeas d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have huz := hsourceBound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [huz.1], huz.2⟩
  have hvTop : MemLp v ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound hvMeas d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hvz := hvbound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hvz.1], hvz.2⟩
  have hwTop : MemLp w ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound (huMeas.sub hvMeas) d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have huz := hsourceBound ⟨z, hz.1, hz.2.1⟩
    have hvz := hvbound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    dsimp [w]
    exact abs_le.mpr ⟨by linarith [huz.1, hvz.2], by linarith [huz.2, hvz.1]⟩
  have huNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact (hsourceBound ⟨z, hz.1, hz.2.1⟩).1
  have hvNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact (hvbound ⟨z, hz.1, hz.2.1⟩).1
  let O : Set (Space n × ℝ) := interior {z | ψ.function z = d.height}
  have hOopen : IsOpen O := isOpen_interior
  have hKO : d.compactSet ⊆ O := hKplateau
  have hOU : O ⊆ D ×ˢ Ioi d.bottom := by
    intro z hz
    change z ∈ interior {y | ψ.function y = d.height} at hz
    have hψmem : z ∈ {y : Space n × ℝ | ψ.function y = d.height} :=
      interior_subset hz
    have hψz : ψ.function z = d.height := hψmem
    have hψnz : ψ.function z ≠ 0 := by
      rw [hψz]
      exact d.height_pos.ne'
    have hzsupport : z ∈ tsupport ψ.function :=
      (subset_tsupport (f := ψ.function)) (Function.mem_support.mpr hψnz)
    exact ψ.support_subset hzsupport
  have hwO : ∀ z, z ∈ O ∩ Q → w z ≤ 0 := by
    intro z hz
    have hzO : z ∈ interior {y | ψ.function y = d.height} := by
      simpa only [O] using hz.1
    have hvz := hvplateau ⟨z, hOU hz.1⟩ hzO
    have huz := (hsourceBound ⟨z, ⟨hz.2.1, hz.2.2.1⟩⟩).2
    dsimp [w]
    linarith
  have hidentity' := hidentity
  have hνsupport' : ν'.support ⊆ Subtype.val ⁻¹' d.compactSet := hνsupport
  have hdist := PParabolic.Equation.LocalEnergy.Weak.height_mass_energy_distribution p D
    d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom T hT
    w hwLp hwTop g hgLp hZTQ A hAmemQ d.compactSet d.isCompact ν' μ' hνsupport'
    (by
      convert hidentity' using 1
      all_goals rfl)
    O hOopen hKO hOU hwO
  have hmonoFlux : ∀ z : Space n × ℝ,
      0 ≤ inner ℝ (A z) (deriv Real.smoothTransition (w z) • g z) := by
    intro z
    have hN : 0 ≤ deriv Real.smoothTransition (w z) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hP := Equation.Internal.pFlux_monotone p (Gsrc z) (Gobs z)
    change 0 ≤ inner ℝ
      (Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z))
      (deriv Real.smoothTransition (w z) • (Gsrc z - Gobs z))
    rw [real_inner_smul_right]
    exact mul_nonneg hN hP
  have hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo d.bottom T → (∀ t, 0 ≤ θ t) →
      (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (u z - v z) * deriv θ z.2) ≤ 0 := by
    intro θ hθsmooth hθcompact hθsupport hθnonneg
    have hdistθ := hdist θ hθsmooth hθcompact hθsupport hθnonneg
    have hfluxNonneg :
        0 ≤ ∫ z in Q, θ z.2 * inner ℝ (A z)
          (deriv Real.smoothTransition (w z) • g z) := by
      apply integral_nonneg_of_ae
      filter_upwards with z
      exact mul_nonneg (hθnonneg z.2) (hmonoFlux z)
    have hsum :
        (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * deriv θ z.2) +
          ∫ z in Q, θ z.2 * inner ℝ (A z)
            (deriv Real.smoothTransition (w z) • g z) ≤ 0 := by
      simpa only [D, Q, PParabolic.spaceTimeCylinder] using hdistθ
    have hfirst : (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * deriv θ z.2) ≤ 0 := by
      linarith
    simpa only [w, PParabolic.Analysis.smoothTransitionPrimitive,
      Real.smoothTransition] using hfirst
  have horder := PParabolic.Comparison.ae_le_of_zero_initial_trace_of_distribution_inequality p D d.domain.geometry.1
    d.domain.geometry.2.2.1 (b := d.bottom) (T := T) (c₀ := d.top)
    hT d.bottom_lt_top
    u v huLp hvLp huTop hvTop huNonneg hvNonneg htrace hweak
  simpa only [D, Q, PParabolic.spaceTimeCylinder] using horder

/-- 
. For the
actual fixed family member and any source-class profile, the comparison order
holds almost everywhere on the full continuation. -/
theorem height_mass_fixed_plateau_order
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (j : ℕ) (v : Space n × ℝ → ℝ)
    (hMember : height_mass_zero_trace_member_package hn p hp d ψ j v)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ) (hA : (ν, u) ∈ sourceFiniteProfileClass p d) :
    ∀ᵐ z ∂volume.restrict (GeneralReference.continuation d.domain d.bottom),
      u z ≤ v z := by
  classical
  rcases hMember with ⟨hKplateau, _hv, hVweak, hvbound, hvplateau,
    hvzero, _hPotential, hVRiesz⟩
  let T : ℕ → ℝ := fun m => d.bottom + (m : ℝ) + 1
  have hT (m : ℕ) : d.bottom < T m := by
    dsimp [T]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  let D := d.domain.carrier
  let Q (m : ℕ) : Set (Space n × ℝ) := D ×ˢ Ioo d.bottom (T m)
  have hcover : (⋃ m : ℕ, Q m) =
      GeneralReference.continuation d.domain d.bottom := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      change z.1 ∈ D ∧ d.bottom < z.2 ∧ z.2 < T m at hm
      exact ⟨hm.1, hm.2.1⟩
    · intro hz
      change z.1 ∈ D ∧ d.bottom < z.2 at hz
      obtain ⟨m, hm⟩ := exists_nat_gt (z.2 - d.bottom)
      apply mem_iUnion.mpr
      refine ⟨m, ?_⟩
      change z.1 ∈ D ∧ d.bottom < z.2 ∧ z.2 < T m
      refine ⟨hz.1, hz.2, ?_⟩
      dsimp [T]
      linarith
  rw [← hcover, ae_restrict_iUnion_iff]
  intro m
  obtain ⟨wU, wV, _hwU, _hwV, _hUval, _hVval,
      ⟨Gsrc, Gobs, _hGsrc, _hGobs, hsrcEnergy, hobsEnergy, _hgradU, _hgradV⟩,
      _hslice⟩ :=
    height_mass_zero_trace_admissibility_finite_horizon_slices
      hn p hp d ν u v hA hVweak
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) hVRiesz
      hvzero (fun z => (hvbound z).1) (hT m)
  have horder := height_mass_fixed_plateau_order_on_horizon
    p d ν u hA (ψ j) v _hv hVweak
    (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))
    hVRiesz hvzero hKplateau hvplateau hvbound (hT m) Gsrc Gobs
    hsrcEnergy hobsEnergy
  have horderQ : ∀ᵐ z ∂volume.restrict (Q m), u z ≤ v z := by
    simpa only [Q, D, PParabolic.spaceTimeCylinder] using horder
  exact horderQ

theorem height_mass_shifted_minimum_riesz {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (u v : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u)
    (hv : IsSuperparabolic p U (fun z => (v z : EReal)))
    (huM : ∀ z ∈ U, u z ∈ Icc 0 M)
    (hvM : ∀ z ∈ U, v z ∈ Icc 0 M)
    (ε : ℝ) (hε : 0 < ε) :
    let w : Space n × ℝ → ℝ := fun z => min (v z) (u z + ε)
    ∃ (G : Space n × ℝ → HilbertVec n) (σ : Measure U),
      IsWeakSupersolutionWith p U w G ∧ IsRieszMeasure p U w σ := by
  let w : Space n × ℝ → ℝ := fun z => min (v z) (u z + ε)
  have hLower : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, 0, ?_⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact (huM y hy).1
  have hLowerAE : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact (huM y hy).1
  have hUpperAE : ∀ᵐ y ∂volume.restrict U, u y ≤ M := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact (huM y hy).2
  obtain ⟨c, hcRep, hcSuper⟩ :=
    IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU u hu hLower
  obtain ⟨G₀, hG₀⟩ :=
    Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u |>.mp hu
  have hInitial :=
    Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph
      hn p U hU u hu hLower
  have hLeb : ∀ᵐ z ∂volume.restrict U,
      Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z := by
    simpa only [Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint] using hInitial.2.1
  have hcAE : ∀ᵐ z ∂volume.restrict U, c z = (u z : EReal) := by
    filter_upwards [hLeb, ae_restrict_mem hU.measurableSet] with z hLebz hz
    rw [hcRep ⟨z, hz⟩]
    exact Regularity.Internal.LocalEnergy.Weak.canonical_representative_identification_at_parabolicLebesguePoint
      hn p U hU u G₀ hG₀ hLower ⟨z, hz⟩ hLebz
  have hcBounds (z : Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ c z ∧ c z ≤ (M : EReal) := by
    rw [hcRep ⟨z, hz⟩]
    exact ⟨Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae
        U u ⟨z, hz⟩ 0 hLowerAE,
      Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae
        U hU u ⟨z, hz⟩ M hUpperAE⟩
  let uCanon : Space n × ℝ → ℝ := fun z => (c z).toReal
  have hCanonCoe (z : Space n × ℝ) (hz : z ∈ U) :
      (uCanon z : EReal) = c z := by
    dsimp [uCanon]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hcBounds z hz).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hcBounds z hz).1)
  have hCanonBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ uCanon z ∧ uCanon z ≤ M := by
    have hlo : (0 : EReal) ≤ (uCanon z : EReal) := by
      rw [hCanonCoe z hz]
      exact (hcBounds z hz).1
    have hhi : (uCanon z : EReal) ≤ (M : EReal) := by
      rw [hCanonCoe z hz]
      exact (hcBounds z hz).2
    exact ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩
  have huCanonAE : uCanon =ᵐ[volume.restrict U] u := by
    filter_upwards [hcAE] with z hz
    have htop : c z ≠ ⊤ := by rw [hz]; exact EReal.coe_ne_top (u z)
    have hbot : c z ≠ ⊥ := by rw [hz]; exact EReal.coe_ne_bot (u z)
    apply EReal.coe_injective
    simpa only [uCanon] using (EReal.coe_toReal htop hbot).trans hz
  have hCanonSuper : IsSuperparabolic p U (fun z => (uCanon z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hcSuper
      (fun z hz => (hCanonCoe z hz).symm)
  have hShift := Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
    p U uCanon hCanonSuper ε
  have hMin := hv.min hShift
  let wCanon : Space n × ℝ → ℝ := fun z => min (v z) (uCanon z + ε)
  have hMinCoe (z : Space n × ℝ) :
      (wCanon z : EReal) = min (v z : EReal) ((uCanon z + ε : ℝ) : EReal) := by
    dsimp [wCanon]
    by_cases h : v z ≤ uCanon z + ε
    · rw [min_eq_left h]
      change (v z : EReal) = min (v z : EReal) ((uCanon z + ε : ℝ) : EReal)
      rw [min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · have h' : uCanon z + ε ≤ v z := le_of_not_ge h
      rw [min_eq_right h']
      change (uCanon z + ε : ℝ) = min (v z : EReal) ((uCanon z + ε : ℝ) : EReal)
      rw [min_eq_right (EReal.coe_le_coe_iff.mpr h')]
  have hSuperCanon : IsSuperparabolic p U (fun z => (wCanon z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hMin
      (fun z hz => hMinCoe z)
  have hCanonMinBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ wCanon z ∧ wCanon z ≤ M := by
    dsimp [wCanon]
    have huBounds := hCanonBounds z hz
    have hvBounds := hvM z hz
    constructor
    · exact le_min hvBounds.1 (by linarith [huBounds.1, hε.le])
    · exact (min_le_left _ _).trans hvBounds.2
  have hLocallyBounded : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ B : ℝ, ∀ y ∈ V ∩ U, |wCanon y| ≤ B := by
    intro z hz
    refine ⟨univ, univ_mem, M, ?_⟩
    intro y hy
    rw [abs_of_nonneg (hCanonMinBounds y hy.2).1]
    exact (hCanonMinBounds y hy.2).2
  have hWeakCanon : IsWeakSupersolution p U wCanon :=
    IsSuperparabolic.isWeakSupersolution hn p hp U hU wCanon hSuperCanon hLocallyBounded
  have hwAE : wCanon =ᵐ[volume.restrict U] w := by
    filter_upwards [huCanonAE] with z hz
    simp only [wCanon, w]
    rw [hz]
  have hWeak : IsWeakSupersolution p U w :=
    IsWeakSupersolution.congr_ae_open p U hU wCanon w hWeakCanon hwAE
  obtain ⟨G, hG⟩ :=
    Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU w |>.mp hWeak
  let σ := rieszMeasure p U hU w hWeak
  refine ⟨G, σ, hG, ?_⟩
  exact rieszMeasure_spec p U hU w hWeak

end PParabolic.Internal.TierC.ParabolicCapacityEqSup

end
