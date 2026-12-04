/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightTraceTestFamily
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof

import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceMass
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightMassPairings
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightPlateauOrder
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSlabCutoff
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.Obstacle.Reduction.BoundaryTruncation
import PParabolic.Obstacle.Reduction.SourceMeasure
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! # Height-mass comparison

Proof-specific fixed-member mass comparison and its final comparison-test
interface for the finite-height parabolic-capacity argument.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

/-- The corrected total-mass comparison (M) for the same fixed height family,
member, actual obstacle measure and source.  ;
source  and
(manuscript, `subsec:capacity-foundations`).
-/
theorem height_mass_fixed_member_mass_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (N : Set (Space n × ℝ)) (T₀ : ℝ)
    (hFamily : PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_zero_trace_fixed_family_horizon_package hn p hp d ψ N T₀)
    (j : ℕ) (v : Space n × ℝ → ℝ)
    (hMember : PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_zero_trace_member_package hn p hp d ψ j v)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ) (hA : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d) :
    let μ := GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)
    let U := GeneralReference.continuation d.domain d.bottom
    ν (Subtype.val ⁻¹' d.compactSet) ≤ μ univ ∧
      (∫ z : U, (ψ j).function z.val ∂ν) ≤ d.height * (μ univ).toReal := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)
  change ν (Subtype.val ⁻¹' d.compactSet) ≤ μ univ ∧
    (∫ z : U, (ψ j).function z.val ∂ν) ≤ d.height * (μ univ).toReal

  rcases hA with ⟨hνlocal, hνregular, hνsupport, hsourceBound, hsourceLocal,
    ⟨Gsource, hGsource, hsourceTests, _htrace, _hprofiles⟩⟩
  letI : IsLocallyFiniteMeasure ν := hνlocal
  letI : Measure.Regular ν := hνregular
  have hνRiesz : IsRieszMeasure p U u ν := by
    refine ⟨hνlocal, hνregular, ⟨Gsource, hGsource, ?_⟩⟩
    intro φ
    exact ⟨(hsourceTests φ).1, (hsourceTests φ).2.2⟩
  have huWeak : IsWeakSupersolution p U u := by
    refine ⟨hsourceLocal, ⟨Gsource, hGsource, ?_⟩⟩
    intro φ hφ
    calc
      0 ≤ ∫ z : U, φ.val z.val ∂ν :=
        integral_nonneg_of_ae (ae_of_all _ (fun z => hφ z.val))
      _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u Gsource φ.val z :=
        (hsourceTests φ).2.2.symm

  rcases hMember with ⟨hKplateau, hvBalayage, hvWeak, hvBounds, hvPlateau,
    hvZero, hvPotential, hμRiesz⟩
  have hUopen : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hsourceBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ u z ∧ u z ≤ d.height := hsourceBound ⟨z, hz⟩
  have hmemberBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ v z ∧ v z ≤ d.height := hvBounds ⟨z, hz⟩

  obtain ⟨vBal, hvBal, hvSuper, _hvWeakBal, _hvNonneg, _hvHeight,
    _hvZeroBal, _hvStripBal, _hvOffSupport⟩ :=
      balayage_properties hn p hp d.domain d.bottom (ψ j)
  have hvEq (z : U) : vBal z.val = v z.val := by
    apply EReal.coe_injective
    rw [hvBal z, hvBalayage z]
  have hvSuperActual : IsSuperparabolic p U (fun z => (v z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hvSuper (fun z hz =>
      congrArg (fun q : ℝ => (q : EReal)) (hvEq ⟨z, hz⟩))

  obtain ⟨vBoundary, hvBoundaryBal, _hvBoundaryWeak, _hvBoundaryNonneg,
      _hvBoundaryHeight, ⟨δ, hδ, hvInitial⟩, hvCollar⟩ :=
    PParabolic.GeneralReference.obstacle_boundary_truncation hn p hp d.domain d.bottom (ψ j)
  have hvBoundaryEq (z : U) : vBoundary z.val = v z.val := by
    apply EReal.coe_injective
    rw [hvBoundaryBal z, hvBalayage z]

  let ε : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hεpos (m : ℕ) : 0 < ε m := by
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    dsimp [ε]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let w : ℕ → Space n × ℝ → ℝ := fun m z => min (v z) (u z + ε m)
  have hshifted (m : ℕ) :
      ∃ G : Space n × ℝ → HilbertVec n, ∃ σ : Measure U,
        IsWeakSupersolutionWith p U (w m) G ∧ IsRieszMeasure p U (w m) σ := by
    dsimp [w]
    exact PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_shifted_minimum_riesz hn p hp U hUopen d.height u v
      huWeak hvSuperActual
      (fun z hz => by
        simpa only [Set.mem_Icc] using hsourceBounds z hz)
      (fun z hz => by
        simpa only [Set.mem_Icc] using hmemberBounds z hz)
      (ε m) (hεpos m)
  choose Gshift σshift hshifted using hshifted
  let wR : ℕ → Space n × ℝ → ℝ := w
  have hweakShifted (m : ℕ) : IsWeakSupersolution p U (wR m) :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hUopen (wR m)).mpr ⟨Gshift m, (hshifted m).1⟩
  have horder := PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_fixed_plateau_order hn p hp d ψ j v
    ⟨hKplateau, hvBalayage, hvWeak, hvBounds, hvPlateau, hvZero,
      hvPotential, hμRiesz⟩ ν u (by
      exact ⟨hνlocal, hνregular, hνsupport, hsourceBound, hsourceLocal,
          ⟨Gsource, hGsource, hsourceTests, _htrace, _hprofiles⟩⟩)
  have hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun m => wR m z) atTop (𝓝 (u z)) := by
    filter_upwards [horder] with z hz
    have hlo (m : ℕ) : u z ≤ wR m z := by
      dsimp [wR, w]
      exact le_min hz (by linarith [hεpos m])
    have hhi (m : ℕ) : wR m z ≤ u z + ε m := by
      dsimp [wR, w]
      exact min_le_right _ _
    have hupper : Tendsto (fun m => u z + ε m) atTop (𝓝 (u z)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add hεlim : Tendsto (fun m => u z + ε m)
          atTop (𝓝 (u z + 0)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlo hhi
  have hshiftedBound : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
        lower ≤ wR m z ∧ wR m z ≤ upper := by
    intro K hK hKU
    refine ⟨0, d.height, ?_⟩
    intro m
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hu := hsourceBounds z (hKU hz)
    have hv := hmemberBounds z (hKU hz)
    constructor
    · dsimp [wR, w]
      exact le_min hv.1 (by linarith [hu.1, hεpos m])
    · dsimp [wR, w]
      exact (min_le_left _ _).trans hv.2

  obtain ⟨_, _hcommonGradient, _hseqIdentity, _hsourceIdentity, htestLimit⟩ :=
    PParabolic.Capacity.Internal.exists_coherent_gradient_with_signed_test_convergence_of_local_ae_limit hn hp U hUopen wR Gshift u
      (fun m => (hshifted m).1) hshiftedBound hlim ν σshift hνRiesz
      (fun m => (hshifted m).2)

  have hKcompact : IsCompact d.compactSet := d.isCompact
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  obtain ⟨χfun, hχsmooth, hχcompact, hχsupport, hχ01, hχnear⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hKcompact hUopen hKU
  let χ : Analysis.smoothTestSubmodule U := ⟨χfun, hχsmooth, hχcompact, hχsupport⟩
  have hχone (z : Space n × ℝ) (hz : z ∈ d.compactSet) : χ.val z = 1 :=
    hχnear.self_of_nhdsSet z hz
  have hlimitχ : Tendsto (fun m => ∫ z : U, χ.val z.val ∂(σshift m)) atTop
      (𝓝 (∫ z : U, χ.val z.val ∂ν)) := (htestLimit χ).2

  have hμfinite : μ univ < ⊤ := by
    have hfinite := PParabolic.GeneralReference.obstacleMeasure_mass_eq_tsupport_mass_and_lt_top hn p hp d.domain d.bottom (ψ j)
    dsimp [U, μ] at hfinite ⊢
    rw [hfinite.1]
    exact hfinite.2
  have hsourceMass := PParabolic.Internal.TierC.ParabolicCapacityEqSup.source_mass_eq_compact_and_capped_test_bound hn p hp d ν u
    ⟨hνlocal, hνregular, hνsupport, hsourceBound, hsourceLocal,
      ⟨Gsource, hGsource, hsourceTests, _htrace, _hprofiles⟩⟩
  have hχsource : (fun z : U => χ.val z.val) =ᵐ[ν] fun _ => (1 : ℝ) := by
    have hsupportAE : ∀ᵐ z ∂ν, z ∈ ν.support :=
      @Measure.support_mem_ae_of_regular U inferInstance inferInstance ν hνregular
    filter_upwards [hsupportAE] with z hz
    exact hχone z.val (hνsupport hz)
  have hχintegral : (∫ z : U, χ.val z.val ∂ν) = (ν univ).toReal := by
    rw [integral_congr_ae hχsource]
    simp [Measure.real]

  have hcutoffBound (m : ℕ) :
      (∫ z : U, χ.val z.val ∂(σshift m)) ≤ (μ univ).toReal := by
    let δm := δ
    obtain ⟨Ncollar, hNopen, hfront, hcollar, _hprofiles⟩ :=
      hvCollar (ε m) (hεpos m)
    let V : Set (Space n × ℝ) := (d.domain.carrier ∩ Ncollar) ×ˢ Ioi d.bottom
    let E : Set (Space n × ℝ) := d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + δm)
    have hVopen : IsOpen V := d.domain.geometry.1.inter hNopen |>.prod isOpen_Ioi
    have hVsub : V ⊆ U := fun z hz => ⟨hz.1.1, hz.2⟩
    have hEopen : IsOpen E := d.domain.geometry.1.prod (isOpen_Ioo)
    have hLcompact : IsCompact (tsupport χ.val) := χ.property.2.1.isCompact
    have hLU : tsupport χ.val ⊆ d.domain.carrier ×ˢ Ioi d.bottom := by
      exact χ.property.2.2
    obtain ⟨ζ, hζ01, hζone, hζDx, hζDt⟩ :=
      PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_slab_cutoff d.domain.carrier d.domain.geometry.1
        d.domain.geometry.2.2.1 d.bottom δm hδ Ncollar hNopen hfront
        (tsupport χ.val) hLcompact hLU
    have hspace : EqOn v (wR m) V := by
      intro z hz
      have hzU : z ∈ U := hVsub hz
      have hsmall : v z ≤ ε m := by
        have hzero := hcollar z.1 hz.1.1 hz.1.2 z.2 (by simpa using hz.2)
        have hsub := le_max_left (vBoundary z - ε m) 0
        rw [hzero] at hsub
        have heq := hvBoundaryEq ⟨z, hzU⟩
        linarith
      have huNonneg := (hsourceBounds z hzU).1
      change v z = min (v z) (u z + ε m)
      rw [min_eq_left (by linarith [hsmall, huNonneg])]
    have hearly : EqOn v (wR m) E := by
      intro z hz
      have hzU : z ∈ U := ⟨hz.1, hz.2.1⟩
      have hvzero := hvInitial z.1 hz.1 z.2 hz.2
      have heq := hvBoundaryEq ⟨z, hzU⟩
      have huNonneg := (hsourceBounds z hzU).1
      change v z = min (v z) (u z + ε m)
      rw [← heq, hvzero]
      rw [min_eq_left (show (0 : ℝ) ≤ u z + ε m from by linarith [hεpos m, huNonneg])]
    have hDx : ∀ z ∈ U, z ∉ V →
        Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z = 0 := by
      intro z hzU hznot
      apply hζDx z ⟨hzU.1, hzU.2⟩
      intro hzN
      exact hznot ⟨⟨hzU.1, hzN⟩, hzU.2⟩
    have hDt : ∀ z ∈ U, z ∉ E →
        Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z ≤ 0 := by
      intro z hzU hznot
      apply hζDt z ⟨hzU.1, hzU.2⟩
      have hlate : d.bottom + δm ≤ z.2 := by
        by_contra hlt
        have hlt' : z.2 < d.bottom + δm := lt_of_not_ge hlt
        exact hznot ⟨hzU.1, ⟨hzU.2, hlt'⟩⟩
      exact hlate
    have hpair := PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_cutoff_pairing_le p U V E hUopen hVopen hVsub
      v (wR m) (hweakShifted m)
      (fun z hz => min_le_left _ _)
      hspace hearly μ (σshift m) hμRiesz (hshifted m).2 ζ hDx hDt
    have hχleζ : ∀ z : U, χ.val z.val ≤ ζ.val z.val := by
      intro z
      by_cases hz : z.val ∈ tsupport χ.val
      · have hζz := hζone hz
        rw [hζz]
        exact (hχ01 z.val).2
      · have hχz : χ.val z.val = 0 := by
          by_contra hne
          exact hz ((subset_tsupport (f := χ.val)) (Function.mem_support.mpr hne))
        rw [hχz]
        exact (hζ01 z.val).1
    letI : IsLocallyFiniteMeasure (σshift m) := ((hshifted m).2).1
    letI : IsLocallyFiniteMeasure μ := hμRiesz.1
    have hχint : Integrable (fun z : U => χ.val z.val) (σshift m) :=
      Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
        (σshift m) χ
    have hζintσ : Integrable (fun z : U => ζ.val z.val) (σshift m) :=
      Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
        (σshift m) ζ
    have hζintμ : Integrable (fun z : U => ζ.val z.val) μ :=
      Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ ζ
    have hχζmono := integral_mono_ae hχint hζintσ (ae_of_all _ hχleζ)
    have hμconst : Integrable (fun _ : U => (1 : ℝ)) μ :=
      (integrable_const_iff).2 (Or.inr ⟨hμfinite⟩)
    have hζμmono := integral_mono_ae hζintμ hμconst
      (ae_of_all _ (fun z => (hζ01 z.val).2))
    have hconst : (∫ z : U, (1 : ℝ) ∂μ) = (μ univ).toReal := by
      simp [Measure.real]
    calc
      (∫ z : U, χ.val z.val ∂(σshift m)) ≤
          ∫ z : U, ζ.val z.val ∂(σshift m) := hχζmono
      _ ≤ ∫ z : U, ζ.val z.val ∂μ := hpair
      _ ≤ ∫ z : U, (1 : ℝ) ∂μ := hζμmono
      _ = (μ univ).toReal := hconst

  have hreal : (ν univ).toReal ≤ (μ univ).toReal := by
    have hlimineq := le_of_tendsto_of_tendsto hlimitχ tendsto_const_nhds
      (Eventually.of_forall hcutoffBound)
    rw [hχintegral] at hlimineq
    exact hlimineq
  have hmass : ν (Subtype.val ⁻¹' d.compactSet) ≤ μ univ := by
    have hνfinite : ν univ < ⊤ := hsourceMass.2.1
    rw [← hsourceMass.1]
    exact (ENNReal.toReal_le_toReal hνfinite.ne hμfinite.ne).mp hreal

  rcases hFamily with ⟨_, hNsubU, _, hfamilyMembers, _, _, _, _, _⟩
  rcases hfamilyMembers j with ⟨hψsmooth, hψcompact, hψsupport, _, hψbounds⟩
  let ψtest : Analysis.smoothTestSubmodule U :=
    ⟨(ψ j).function, hψsmooth, hψcompact, hψsupport.trans hNsubU⟩
  have hψbound (z : Space n × ℝ) :
      0 ≤ ψtest.val z ∧ ψtest.val z ≤ d.height := hψbounds z
  have hweighted := (PParabolic.Internal.TierC.ParabolicCapacityEqSup.source_mass_eq_compact_and_capped_test_bound hn p hp d ν u
    ⟨hνlocal, hνregular, hνsupport, hsourceBound, hsourceLocal,
      ⟨Gsource, hGsource, hsourceTests, _htrace, _hprofiles⟩⟩).2.2 ψtest hψbound
  refine ⟨hmass, ?_⟩
  calc
    (∫ z : U, (ψ j).function z.val ∂ν) ≤
        d.height * (ν (Subtype.val ⁻¹' d.compactSet)).toReal := by
          simpa only [ψtest] using hweighted.2
    _ ≤ d.height * (μ univ).toReal :=
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hμfinite.ne hmass) d.height_pos.le


/-- For one fixed smooth outer-obstacle family, every member’s actual potential and Riesz witness has mass at least that of each admissible source on the compact set. (manuscript, `subsec:capacity-foundations`) -/
theorem height_mass_comparison_test
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∃ (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (N : Set (Space n × ℝ)) (T₀ : ℝ),
      PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_zero_trace_fixed_family_horizon_package
        hn p hp d ψ N T₀ ∧
      ∀ j, ∃ v : Space n × ℝ → ℝ,
        PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_zero_trace_member_package hn p hp d ψ j v ∧
        ∀ (ν : Measure (GeneralReference.continuation d.domain d.bottom))
          (u : Space n × ℝ → ℝ),
          (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d →
          ν (Subtype.val ⁻¹' d.compactSet) ≤
            GeneralReference.obstacleMeasure hn p hp d.domain d.bottom
              (ψ j) univ := by
  obtain ⟨ψ, N, T₀, hFamily, hMembers⟩ :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_zero_trace_admissibility hn p hp d
  refine ⟨ψ, N, T₀, hFamily, ?_⟩
  intro j
  obtain ⟨v, hMember, _hAdmissibility⟩ := hMembers j
  refine ⟨v, hMember, ?_⟩
  intro ν u hA
  exact (PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_fixed_member_mass_comparison
    hn p hp d ψ N T₀ hFamily j v hMember ν u hA).1


end PParabolic.Internal.TierC.ParabolicCapacityEqSup

end
