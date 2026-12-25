/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.SourceRestriction.BoundedDensity
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound

import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
import PParabolic.Existence.Reaction.JointEnergyIdentity
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.GeneralReference.Capacity.SourceRestriction.SameSourceComparison
import PParabolic.GeneralReference.Capacity.SourceRestriction.ZeroDataPaths
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import Mathlib.Tactic

/-! Proof-specific homogeneous-tail construction for source restriction. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierC.SourceRestriction

theorem compact_source_time_gap {n : ℕ}
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    ∃ b₀ c : ℝ, d.bottom < b₀ ∧ b₀ < c ∧ c < d.top ∧
      ∀ y ∈ d.compactSet, b₀ < y.2 ∧ y.2 < c := by
  classical
  by_cases hK : (d.compactSet).Nonempty
  · let S : Set ℝ := Prod.snd '' d.compactSet
    have hScompact : IsCompact S := by
      exact d.isCompact.image continuous_snd
    have hSne : S.Nonempty := Set.image_nonempty.mpr hK
    obtain ⟨lo, hloS, hlo⟩ := hScompact.exists_isMinOn hSne continuousOn_id
    obtain ⟨hi, hhiS, hhi⟩ := hScompact.exists_isMaxOn hSne continuousOn_id
    rcases hloS with ⟨y₀, hy₀, hloEq⟩
    have hloD : d.bottom < lo := by
      rw [← hloEq]
      exact (d.subset hy₀).2.1
    rcases hhiS with ⟨y₁, hy₁, hhiEq⟩
    have hiS : hi ∈ S := ⟨y₁, hy₁, hhiEq⟩
    have hhiD : hi < d.top := by
      rw [← hhiEq]
      exact (d.subset hy₁).2.2
    refine ⟨(d.bottom + lo) / 2, (hi + d.top) / 2, ?_, ?_, ?_, ?_⟩
    · linarith
    · have hle : lo ≤ hi := hlo hiS
      linarith
    · linarith
    · intro y hy
      have hlo' : lo ≤ y.2 := hlo ⟨y, hy, rfl⟩
      have hhi' : y.2 ≤ hi := hhi ⟨y, hy, rfl⟩
      constructor <;> linarith
  · let b₀ := (2 * d.bottom + d.top) / 3
    let c := (d.bottom + 2 * d.top) / 3
    refine ⟨b₀, c, ?_, ?_, ?_, ?_⟩
    · dsimp [b₀]
      linarith [d.bottom_lt_top]
    · dsimp [b₀, c]
      linarith [d.bottom_lt_top]
    · dsimp [c]
      linarith [d.bottom_lt_top]
    · intro y hy
      exact (hK ⟨y, hy⟩).elim

theorem ae_eq_zero_of_sections {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : AEStronglyMeasurable U (volume.restrict (D ×ˢ Ioo b T)))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂volume.restrict D, U (x,t) = 0) :
    ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), U y = 0 := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let τ : Measure ℝ := volume.restrict (Ioo b T)
  have hμτ : μ.prod τ = volume.restrict (D ×ˢ Ioo b T) := by
    dsimp [μ, τ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hUprod : AEStronglyMeasurable U (μ.prod τ) := by
    rw [hμτ]
    exact hU
  let W := hUprod.mk U
  have hWmeas : Measurable W := hUprod.stronglyMeasurable_mk.measurable
  have hWae : W =ᵐ[μ.prod τ] U := hUprod.ae_eq_mk.symm
  have hWsections : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, W (x,t) = U (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae hWae)
  have hsections' : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, W (x,t) = 0 := by
    filter_upwards [hsections, hWsections] with t hsec hrep
    filter_upwards [hsec, hrep] with x hz hr
    rw [hr, hz]
  have hWzeroSet : MeasurableSet {y : PParabolic.Space n × ℝ | W y = 0} :=
    measurableSet_eq_fun hWmeas measurable_const
  have hWzero : ∀ᵐ y ∂μ.prod τ, W y = 0 :=
    (Measure.ae_prod_iff_ae_ae hWzeroSet).mpr
      ((Measure.ae_ae_comm hWzeroSet).mpr hsections')
  have hUzero : ∀ᵐ y ∂μ.prod τ, U y = 0 := by
    filter_upwards [hWzero, hWae] with y hz hr
    exact hr.symm.trans hz
  rw [hμτ] at hUzero
  exact hUzero

theorem ae_value_bounds_of_prod_sections {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {τ : Measure β} [SFinite μ] [SFinite τ] (U : α × β → ℝ)
    (hU : AEStronglyMeasurable U (μ.prod τ)) (a : ℝ)
    (hsections : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, 0 ≤ U (x,t) ∧ U (x,t) ≤ a) :
    ∀ᵐ y ∂μ.prod τ, 0 ≤ U y ∧ U y ≤ a := by
  let W := hU.mk U
  have hWmeas : Measurable W := hU.stronglyMeasurable_mk.measurable
  have hWae : W =ᵐ[μ.prod τ] U := hU.ae_eq_mk.symm
  have hWsections : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, W (x,t) = U (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae hWae)
  have hWbounds : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ,
      0 ≤ W (x,t) ∧ W (x,t) ≤ a := by
    filter_upwards [hsections, hWsections] with t hs hr
    filter_upwards [hs, hr] with x h hx
    rw [hx]
    exact h
  have hset : MeasurableSet {y : α × β | 0 ≤ W y ∧ W y ≤ a} :=
    (measurableSet_le measurable_const hWmeas).inter
      (measurableSet_le hWmeas measurable_const)
  have hWbound : ∀ᵐ y ∂μ.prod τ, 0 ≤ W y ∧ W y ≤ a :=
    (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hWbounds)
  filter_upwards [hWbound, hWae] with y hy heq
  rw [← heq]
  exact hy
/-- (manuscript, `s:source-restriction`): the same
bounded-density solution selected by  continues
homogeneously after the compact source ends. Its global height bound, global
zero-reference profile, and full Riesz identity are packaged for the actual
density measure so later capacity arguments share one solution and profile. -/
theorem homogeneous_tail_profile
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f y)
    (hub : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A),
      0 ≤ u y ∧ u y ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in PParabolic.GeneralReference.cylinder A, f y * φ.val y) :
    let K := d.compactSet
    let Ω := PParabolic.GeneralReference.continuation d.domain d.bottom
    let g := PParabolic.Capacity.sourceDensityVersion A K f hf
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal
        (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g y)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ Subtype.val ⁻¹' K ∧ ν Set.univ < ⊤ ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          AEStronglyMeasurable v (volume.restrict Ω) ∧
          (∀ y ∈ Ω, 0 ≤ v y ∧ v y ≤ d.height) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
            p Ω v ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v H ∧
          PParabolic.GeneralReference.HasZeroReferenceValues p d.domain d.bottom v ∧
          PParabolic.GeneralReference.IsPotentialRieszMeasure p Ω
            (fun z => (v z.val : EReal)) ν := by
  classical
  dsimp only
  let K := d.compactSet
  let Ω := PParabolic.GeneralReference.continuation d.domain d.bottom
  let g := PParabolic.Capacity.sourceDensityVersion A K f hf
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal
      (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g y)))
  have hsource := PParabolic.Capacity.sourceDensityVersion_spec hn p hp A d hsub u f G hu hf hf0 hub heq
  rcases hsource with ⟨hρmeas₀, hρbound₀, hρsupp₀, hρae, hfK, hgK,
    hνfin, hνloc, hνreg, hνsupp,
    hνunivK, hνmass, hνpair⟩
  obtain ⟨P, z, δ, V, H, v, gradV, hsolution, hwitness, henergy, hsections,
    hcompat, hvm, hVeq, hlocal, hcoherent, hGradEq, hvpos, hsourceEq, hbound⟩ :=
    PParabolic.Internal.TierC.SourceRestriction.compare_same_source hn p hp A d hsub u f G hu hf hf0 hub heq
  refine ⟨hνloc, hνreg, ?_, hνfin, ?_⟩
  · change ν.support ⊆ {z : Ω | z.val ∈ K}
    exact hνsupp
  · let D := d.domain.carrier
    let b := d.bottom
    let T₀ := d.top
    let ρ := g
    let M := (eLpNorm f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A))).toReal
    let hpE := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp
    have hρmeas : Measurable ρ := by simpa [ρ, g, K] using hρmeas₀
    have hρbound : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ M := by
      simpa [ρ, g, K, M] using hρbound₀
    obtain ⟨b₀, c₀, hbb₀, hb₀c₀, hc₀T₀, hgap⟩ :=
      PParabolic.Internal.TierC.SourceRestriction.compact_source_time_gap d
    have hρzeroAfter : ∀ x t, c₀ ≤ t → ρ (x,t) = 0 := by
      intro x t hct
      have hyK : (x,t) ∉ K := by
        intro hy
        exact (not_lt_of_ge hct) (hgap (x,t) hy).2
      simp [ρ, g, PParabolic.Capacity.sourceDensityVersion, K, hyK]
    have hρzeroBefore : ∀ x t, t ≤ b₀ → ρ (x,t) = 0 := by
      intro x t htb
      have hyK : (x,t) ∉ K := by
        intro hy
        exact (not_lt_of_ge htb) (hgap (x,t) hy).1
      simp [ρ, g, PParabolic.Capacity.sourceDensityVersion, K, hyK]
    have hReaction (S : ℝ) (hS : b < S) :
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b S M
          (fun x t _ => ρ (x,t.val)) := by
      have hmeas : Measurable (fun y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b S => ρ (y.1,y.2.val)) :=
        hρmeas.comp (measurable_fst.prodMk
          (measurable_subtype_coe.comp measurable_snd))
      refine ⟨⟨fun _ => hmeas.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
      filter_upwards with y
      refine ⟨?_, antitone_const⟩
      intro s
      rw [abs_of_nonneg ((hρbound (y.1,y.2.val)).1)]
      exact (hρbound (y.1,y.2.val)).2
    have hzeroReaction (c S : ℝ) (hS : c < S) :
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D c S 0
          (fun _ _ _ => 0) := by
      refine ⟨⟨fun _ => measurable_const.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
      exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
    have hD : IsOpen D := d.domain.geometry.1
    have hDb : Bornology.IsBounded D := d.domain.geometry.2.2.1
    have hCM₀ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T₀ =
        volume.restrict (PParabolic.spaceTimeCylinder D b T₀) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hbound₀ : ∀ᵐ y ∂volume.restrict
        (PParabolic.spaceTimeCylinder D b T₀),
        0 ≤ v y ∧ v y ≤ d.height := by
      filter_upwards [hbound, hvpos T₀ d.bottom_lt_top] with y hy hpv
      exact ⟨hpv, hy.1.trans hy.2⟩
    have hboundST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        D b T₀, 0 ≤ v (y.1,y.2.val) ∧ v (y.1,y.2.val) ≤ d.height := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
        (P := fun y => 0 ≤ v y ∧ v y ≤ d.height)).mpr
      rw [hCM₀]
      exact hbound₀
    have hboundSlices₀ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
          (P := fun y => 0 ≤ v y ∧ v y ≤ d.height)).mp hboundST)
    have hVeqST : ∀ᵐ y ∂volume.restrict
        (PParabolic.spaceTimeCylinder D b T₀),
        v y = V T₀ d.bottom_lt_top y := by
      exact hVeq T₀ d.bottom_lt_top
    have hVeqCM := hVeqST
    rw [← hCM₀] at hVeqCM
    have hVeqSlices :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
          (P := fun y => v y = V T₀ d.bottom_lt_top y)).mpr hVeqCM)
    have hPboundTop : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (P T₀ d.bottom_lt_top).interior t x ∧
            (P T₀ d.bottom_lt_top).interior t x ≤ d.height := by
      filter_upwards [
        (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mpr hboundSlices₀,
        hVeqSlices,
        hsections T₀ d.bottom_lt_top] with t hv hEq hpath
      filter_upwards [hv, hEq, hpath.1] with x hx hEq hpath
      constructor
      · calc
          0 ≤ v (x,t.val) := hx.1
          _ = V T₀ d.bottom_lt_top (x,t.val) := hEq
          _ = (P T₀ d.bottom_lt_top).interior t x := hpath
      · calc
          (P T₀ d.bottom_lt_top).interior t x =
              V T₀ d.bottom_lt_top (x,t.val) := hpath.symm
          _ = v (x,t.val) := hEq.symm
          _ ≤ d.height := hx.2
    let Tgap : Set (PParabolic.FunctionSpaces.Evolution.Time b T₀) :=
      Subtype.val ⁻¹' Ioo c₀ T₀
    have hgapvol : volume (Ioo c₀ T₀) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc₀T₀)).ne'
    have hgapmeasure :
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀ Tgap ≠ 0 := by
      have hsubgap : Ioo c₀ T₀ ⊆ Ioo b T₀ := fun _ ht =>
        ⟨lt_trans hbb₀ (lt_trans hb₀c₀ ht.1), ht.2⟩
      calc
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀ Tgap =
            (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T₀ → ℝ)
              (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀)) (Ioo c₀ T₀) := by
                change (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀)
                    (Subtype.val ⁻¹' Ioo c₀ T₀) = _
                exact (Measure.map_apply measurable_subtype_coe measurableSet_Ioo).symm
        _ = (volume.restrict (Ioo b T₀)) (Ioo c₀ T₀) := by
              rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure]
        _ = volume (Ioo c₀ T₀) := by
              rw [Measure.restrict_apply' measurableSet_Ioo,
                inter_eq_left.mpr hsubgap]
        _ ≠ 0 := hgapvol
    have hPboundGap : ∀ᵐ t ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T₀).restrict Tgap,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (P T₀ d.bottom_lt_top).interior t x ∧
            (P T₀ d.bottom_lt_top).interior t x ≤ d.height := by
      exact hPboundTop.filter_mono (ae_mono Measure.restrict_le_self)
    obtain ⟨tC, htCGap, hcBound⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hgapmeasure hPboundGap
    let c := tC.val
    have hcGap : c₀ < c ∧ c < T₀ := htCGap
    have hbc : b < c := lt_trans hbb₀ (lt_trans hb₀c₀ hcGap.1)
    have hcT₀ : c < T₀ := hcGap.2
    have hcBoundPath : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (P T₀ d.bottom_lt_top).interior tC x ∧
          (P T₀ d.bottom_lt_top).interior tC x ≤ d.height := by
      exact hcBound
    let tCclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₀ :=
      ⟨c, le_of_lt hbc, le_of_lt hcT₀⟩
    have htailBound (S : ℝ) (hS : c < S) :
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c S,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            0 ≤ (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath
              (P S (lt_trans hbb₀ (lt_trans hb₀c₀ (lt_trans hcGap.1 hS))))
              hbc.le le_rfl) t x ∧
            (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath
              (P S (lt_trans hbb₀ (lt_trans hb₀c₀ (lt_trans hcGap.1 hS))))
              hbc.le le_rfl) t x ≤ d.height := by
      intro t
      let hST : d.bottom < S := lt_trans hbb₀ (lt_trans hb₀c₀ (lt_trans hcGap.1 hS))
      let Pₛ := P S hST
      have hcS : c < S := hS
      have hcompatAtC : Pₛ ⟨c, le_of_lt hbc, le_of_lt hcS⟩ =
          (P T₀ d.bottom_lt_top) tCclosed := by
        simpa [tCclosed] using (hcompat S hST T₀ d.bottom_lt_top c
          (le_of_lt hbc) (le_of_lt hcS) (le_of_lt hcT₀))
      have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ Pₛ ⟨c, le_of_lt hbc, le_of_lt hcS⟩ x ∧
            Pₛ ⟨c, le_of_lt hbc, le_of_lt hcS⟩ x ≤ d.height := by
        filter_upwards [hcBoundPath] with x hx
        have hx' : 0 ≤ (P T₀ d.bottom_lt_top) tCclosed x ∧
            (P T₀ d.bottom_lt_top) tCclosed x ≤ d.height := by
          have htime : PParabolic.FunctionSpaces.Evolution.Time.toClosed tC = tCclosed := by
            apply Subtype.ext
            rfl
          simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior, htime] using hx
        rw [hcompatAtC]
        exact hx'
      have hpost := (hsolution S hST).homogeneous_continuation
        (le_of_lt hbc) hcS (by
          intro x t hct
          exact (by simpa [ρ, g] using
            hρzeroAfter x t (le_trans hcGap.1.le hct)))
      have hzeroReaction :
          PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D c S 0
            (fun _ _ _ => 0) := by
        refine ⟨⟨fun _ => measurable_const.nullMeasurable,
          Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
        exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
      have hpostBound := hpost.interval_invariant hpE hcS
        hzeroReaction hinit (Eventually.of_forall fun _ => le_rfl)
        (Eventually.of_forall fun _ => le_rfl)
      exact hpostBound t
    have htailAE (S : ℝ) (hS : T₀ < S) :
        ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo c S),
          0 ≤ v y ∧ v y ≤ d.height := by
      have hT : d.bottom < S := lt_trans d.bottom_lt_top hS
      have hCS : c < S := lt_trans hcT₀ hS
      have hsubTail : D ×ˢ Ioo c S ⊆ D ×ˢ Ioo b S := by
        rintro ⟨x,t⟩ ⟨hx,ht,hTS⟩
        exact ⟨hx, lt_trans hbc ht, hTS⟩
      have hVeqTail : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo c S),
          v y = V S hT y :=
        (hVeq S hT).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hsubTail))
      have hCM_S : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
          volume.restrict (D ×ˢ Ioo b S) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hVmeasFull : AEStronglyMeasurable (V S hT)
          (volume.restrict (D ×ˢ Ioo b S)) := by
        rw [← hCM_S]
        exact (henergy S hT).value_memLp.aestronglyMeasurable
      have hVmeasTail : AEStronglyMeasurable (V S hT)
          (volume.restrict (D ×ˢ Ioo c S)) :=
        hVmeasFull.mono_measure (Measure.restrict_mono_set volume hsubTail)
      have htimeSubset : Ioo c S ⊆ Ioo b S := fun _ ht =>
        ⟨lt_trans hbc ht.1, ht.2⟩
      let inc := PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion
        (b := b) (a := c) (c := S) (T := S) hbc.le (le_rfl : S ≤ S)
      have hsectionsTail :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion
          (b := b) (a := c) (c := S) (T := S) hbc.le (le_rfl : S ≤ S)).ae (hsections S hT)
      have hpathTail :
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c S,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              0 ≤ (P S hT).interior (inc t) x ∧
              (P S hT).interior (inc t) x ≤ d.height := by
        exact Eventually.of_forall fun t => by
          let tC : PParabolic.FunctionSpaces.Evolution.ClosedTime c S :=
            ⟨t.val, t.property.1.le, t.property.2.le⟩
          have hboundC := htailBound S hCS tC
          simpa [tC, PParabolic.FunctionSpaces.Evolution.HPath.interior,
            PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath, inc,
            PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion,
            PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion,
            PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hboundC
      have hVboundTime :
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c S,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              0 ≤ V S hT (x,t.val) ∧ V S hT (x,t.val) ≤ d.height := by
        filter_upwards [hpathTail, hsectionsTail] with t hp hsec
        filter_upwards [hp, hsec.1] with x hp hsec
        constructor
        · calc
            0 ≤ (P S hT).interior (inc t) x := hp.1
            _ = V S hT (x,t.val) := by
              simpa [inc, PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion] using hsec.symm
        · calc
            V S hT (x,t.val) = (P S hT).interior (inc t) x := by
              simpa [inc, PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion] using hsec
            _ ≤ d.height := hp.2
      have hVboundTail :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
          (b := c) (T := S)
          (P := fun t : ℝ => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            0 ≤ V S hT (x,t) ∧ V S hT (x,t) ≤ d.height)).mp hVboundTime
      have hVboundRaw := PParabolic.Supersolutions.Internal.Continuation.ae_bounds_of_sections
        (V S hT) hVmeasTail hVboundTail
      filter_upwards [hVeqTail, hVboundRaw] with y heq hy
      rw [heq]
      exact hy
    have hvBoundGlobal : ∀ᵐ y ∂volume.restrict Ω,
        0 ≤ v y ∧ v y ≤ d.height := by
      let Q : ℕ → Set (PParabolic.Space n × ℝ) :=
        fun k => D ×ˢ Ioo b (T₀ + (k : ℝ) + 1)
      have hcover : (⋃ k, Q k) = Ω := by
        ext y
        constructor
        · intro hy
          obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
          exact ⟨hk.1,hk.2.1⟩
        · intro hy
          obtain ⟨k,hk⟩ := exists_nat_gt (y.2 - T₀)
          apply Set.mem_iUnion.mpr
          refine ⟨k, hy.1, ?_, ?_⟩
          · exact hy.2
          · linarith
      rw [← hcover, ae_restrict_iUnion_iff]
      intro k
      let S := T₀ + (k : ℝ) + 1
      have hS : T₀ < S := by dsimp [S]; have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      have hbefore : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T₀),
          0 ≤ v y ∧ v y ≤ d.height := hbound₀
      have hafter : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo c S),
          0 ≤ v y ∧ v y ≤ d.height := htailAE S hS
      have hsplit : D ×ˢ Ioo b S =
          (D ×ˢ Ioo b T₀) ∪ (D ×ˢ Ioo c S) := by
        ext y
        constructor
        · rintro ⟨hyD, hbS, hST⟩
          by_cases hyt : y.2 < T₀
          · exact Or.inl ⟨hyD, hbS, hyt⟩
          · exact Or.inr ⟨hyD, lt_of_lt_of_le hcT₀ (le_of_not_gt hyt), hST⟩
        · rintro (⟨hyD, hbT, hTT⟩ | ⟨hyD, hct, hTS⟩)
          · exact ⟨hyD, hbT, lt_trans hTT hS⟩
          · exact ⟨hyD, lt_trans hbc hct, hTS⟩
      have hunion : ∀ᵐ y ∂volume.restrict
          ((D ×ˢ Ioo b T₀) ∪ (D ×ˢ Ioo c S)),
          0 ≤ v y ∧ v y ≤ d.height := by
        rw [ae_restrict_union_iff]
        exact ⟨hbefore, hafter⟩
      change ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b S),
        0 ≤ v y ∧ v y ≤ d.height
      rw [hsplit]
      exact hunion
    have hpreReaction :
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b b₀ 0
          (fun x t _ => ρ (x,t.val)) := by
      have hmeas : Measurable (fun y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b b₀ => ρ (y.1,y.2.val)) :=
        hρmeas.comp (measurable_fst.prodMk
          (measurable_subtype_coe.comp measurable_snd))
      refine ⟨⟨fun _ => hmeas.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
      filter_upwards with y
      have hyzero : ρ (y.1,y.2.val) = 0 :=
        hρzeroBefore y.1 y.2.val y.2.property.2.le
      exact ⟨fun _ => by simp [hyzero], antitone_const⟩
    have hpreInitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧
          (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      rw [hx]
      exact ⟨le_rfl, le_rfl⟩
    have hpreBounds := (hsolution b₀ hbb₀).interval_invariant hpE hbb₀
      hpreReaction (a := 0) hpreInitial
      (Eventually.of_forall fun y => by
        have hz := hρzeroBefore y.1 y.2.val y.2.property.2.le
        simp [hz])
      (Eventually.of_forall fun y => by
        have hz := hρzeroBefore y.1 y.2.val y.2.property.2.le
        simp [hz])
    have hprePathZero (t : PParabolic.FunctionSpaces.Evolution.Time b b₀) :
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          (P b₀ hbb₀).interior t x = 0 := by
      have hbound := hpreBounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      filter_upwards [hbound] with x hx
      exact le_antisymm hx.2 hx.1
    have hpreSections :
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b b₀,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            V b₀ hbb₀ (x,t.val) = 0 := by
      filter_upwards [hsections b₀ hbb₀] with t hs
      filter_upwards [hprePathZero t, hs.1] with x hz hv
      rw [hv]
      exact hz
    have hpreCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b b₀ =
        volume.restrict (D ×ˢ Ioo b b₀) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hpreVmeas : AEStronglyMeasurable (V b₀ hbb₀)
        (volume.restrict (D ×ˢ Ioo b b₀)) := by
      rw [← hpreCM]
      exact (henergy b₀ hbb₀).value_memLp.aestronglyMeasurable
    have hpreVstrip := PParabolic.Internal.TierC.SourceRestriction.ae_eq_zero_of_sections (V b₀ hbb₀) hpreVmeas
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
        (b := b) (T := b₀)
        (P := fun t : ℝ => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          V b₀ hbb₀ (x,t) = 0)).mp hpreSections)
    have hstrip : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b b₀), v y = 0 := by
      filter_upwards [hpreVstrip, hVeq b₀ hbb₀] with y hz hv
      rw [hv]
      exact hz
    let vclip : PParabolic.Space n × ℝ → ℝ :=
      fun y => max 0 (min d.height (v y))
    have hvclipAE : vclip =ᵐ[volume.restrict Ω] v := by
      filter_upwards [hvBoundGlobal] with y hy
      dsimp [vclip]
      rw [min_eq_right hy.2, max_eq_right hy.1]
    have hvclipMeas : AEStronglyMeasurable vclip (volume.restrict Ω) :=
      hvm.congr hvclipAE.symm
    have hvclipPointwise : ∀ y ∈ Ω, 0 ≤ vclip y ∧ vclip y ≤ d.height := by
      intro y hy
      dsimp [vclip]
      constructor
      · exact le_max_left _ _
      · exact max_le (le_of_lt d.height_pos) (min_le_left _ _)
    have hlocalClip :
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
          p Ω vclip := by
      refine ⟨hvclipMeas, ?_⟩
      intro E hE a T haT hcompact hsubset
      obtain ⟨w,hw,hweq⟩ := hlocal.2 E hE a T haT hcompact hsubset
      have hET : PParabolic.spaceTimeCylinder E a T ⊆ Ω :=
        subset_closure.trans hsubset
      let μ : Measure (PParabolic.Space n) := volume.restrict E
      let τ : Measure ℝ := volume.restrict (Ioo a T)
      have hμτ : μ.prod τ = volume.restrict
          (PParabolic.spaceTimeCylinder E a T) := by
        dsimp [μ, τ, PParabolic.spaceTimeCylinder]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hclip : vclip =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder E a T)] v :=
        hvclipAE.filter_mono (ae_mono
          (Measure.restrict_mono_set volume hET))
      have hclipSections : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ,
          vclip (x,t) = v (x,t) := by
        have hp : vclip =ᵐ[μ.prod τ] v := by rw [hμτ]; exact hclip
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hp
      refine ⟨w, hw, ?_⟩
      filter_upwards [hweq, hclipSections] with t ht hc
      filter_upwards [ht, hc] with x hx hcx
      exact hx.trans hcx.symm
    have hcoherentClip :
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p Ω vclip gradV := by
      refine ⟨hcoherent.1, ?_⟩
      intro E hE a T haT hcompact hsubset
      have hET : PParabolic.spaceTimeCylinder E a T ⊆ Ω :=
        subset_closure.trans hsubset
      have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a T =
          volume.restrict (PParabolic.spaceTimeCylinder E a T) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
      have hclipRaw : vclip =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder E a T)] v :=
        hvclipAE.filter_mono (ae_mono
          (Measure.restrict_mono_set volume hET))
      have hclip : vclip =ᵐ[
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a T] v := by
        rw [hCM]
        exact hclipRaw
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
        (h := hcoherent.2 E hE a T haT hcompact hsubset)
        hclip.symm (EventuallyEq.rfl)
    have hstripClip : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b b₀),
        vclip y = 0 := by
      have hpreΩ : D ×ˢ Ioo b b₀ ⊆ Ω := by
        rintro ⟨x,t⟩ ⟨hx,ht,hbt⟩
        exact ⟨hx,ht⟩
      have hclipStrip := hvclipAE.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hpreΩ))
      filter_upwards [hclipStrip, hstrip] with y hv hz
      rw [hv, hz]
    have hρzeroOutsideK : ∀ y, y ∉ K → ρ y = 0 := by
      intro y hy
      have hnot : y ∉ tsupport ρ := by
        intro ht
        exact hy (by simpa [ρ, g, K] using hρsupp₀ ht)
      exact image_eq_zero_of_notMem_tsupport hnot
    have hρIntK : IntegrableOn ρ K volume := by
      simpa [ρ, g, K] using hgK
    let C : ℝ := d.height * ∫ y in K, ρ y
    have hCnonneg : 0 ≤ C := by
      apply mul_nonneg (le_of_lt d.height_pos)
      apply integral_nonneg_of_ae
      filter_upwards with y
      exact (hρbound y).1
    have hfiniteGradient (S : ℝ) (hS : b < S) :
        Integrable (fun y => ‖gradV y‖ ^ p.val)
          (volume.restrict (D ×ˢ Ioo b S)) ∧
        (∫ y in D ×ˢ Ioo b S, ‖gradV y‖ ^ p.val) ≤ C := by
      let hT : d.bottom < S := by simpa [b] using hS
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b S
      have hQΩ : Q ⊆ Ω := fun _ hy => ⟨hy.1,hy.2.1⟩
      have hQmeas : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
      have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
          volume.restrict Q := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      let hE := henergy S hT
      have hHmemST :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mpr
          hE.gradient_memLp
      have hHpowST : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
            ‖H S hT (y.1,y.2.val)‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        simpa only [PParabolic.Exponent.q_toReal] using
          hHmemST.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have hHpowRaw : Integrable (fun y => ‖H S hT y‖ ^ p.val)
          (volume.restrict Q) := by
        rw [← hCM]
        simpa only [PParabolic.Exponent.q_toReal] using
          hE.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      obtain ⟨U,J,hrep,hUm,hJm,hEI⟩ :=
        (hwitness S hT).exists_joint_energy_representatives hpE hT (hReaction S hT)
      have hVbound : ∀ᵐ y ∂volume.restrict Q,
          0 ≤ V S hT y ∧ V S hT y ≤ d.height := by
        have hvQ := hvBoundGlobal.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQΩ))
        filter_upwards [hvQ, hVeq S hT] with y hv hvq
        rw [← hvq]
        exact hv
      have hVboundST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S,
          0 ≤ V S hT (y.1,y.2.val) ∧ V S hT (y.1,y.2.val) ≤ d.height := by
        apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
          (P := fun y => 0 ≤ V S hT y ∧ V S hT y ≤ d.height)).mpr
        rw [hCM]
        exact hVbound
      have hVboundSlices :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVboundST
      have hUsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            0 ≤ U (x,t) ∧ U (x,t) ≤ d.height := by
        filter_upwards [hVboundSlices, hsections S hT, hrep.2.2] with t hv hs hu
        filter_upwards [hv,hs.1,hu.1] with x hx hV hU
        rw [hV.trans hU.symm] at hx
        exact hx
      let μ := PParabolic.FunctionSpaces.spatialMeasure D
      let τ := PParabolic.FunctionSpaces.Evolution.timeMeasure b S
      have hUboundST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S,
          0 ≤ U y ∧ U y ≤ d.height := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, μ, τ] using
          PParabolic.Internal.TierC.SourceRestriction.ae_value_bounds_of_prod_sections U hUm.aestronglyMeasurable
            d.height hUsections
      have hρMemST : MemLp
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
            ρ (y.1,y.2.val)) 1
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        simpa [ρ] using
          PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp
            (hg := hReaction S hT) (hD := hDb)
            (z := fun _ : PParabolic.Space n ×
              PParabolic.FunctionSpaces.Evolution.Time b S => 0)
            aestronglyMeasurable_const 1
      have hρIntST : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
            ρ (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) :=
        memLp_one_iff_integrable.mp hρMemST
      have hρUMemST :=
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp
          (hg := hReaction S hT) hDb hrep.1 2
      have hρUIntST : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
            ρ (y.1,y.2.val) * U y)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        exact hρUMemST.integrable_mul hUm
      have hρWorkLe : (∫ y,
          ρ (y.1,y.2.val) * U y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) ≤
          d.height * (∫ y,
            ρ (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        have hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S,
            ρ (y.1,y.2.val) * U y ≤ d.height * ρ (y.1,y.2.val) := by
          filter_upwards [hUboundST] with y hy
          exact (mul_le_mul_of_nonneg_left hy.2 (hρbound (y.1,y.2.val)).1).trans_eq
            (by ring)
        calc
          _ ≤ ∫ y, d.height * ρ (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S :=
            integral_mono_ae hρUIntST (hρIntST.const_mul d.height) hbound
          _ = d.height * ∫ y, ρ (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S :=
            integral_const_mul d.height _
      have hρRawMem :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mp
          hρMemST
      have hρRawInt : Integrable ρ (volume.restrict Q) := by
        rw [← hCM]
        exact memLp_one_iff_integrable.mp hρRawMem
      have hρIntInter : IntegrableOn ρ (Q ∩ K) volume :=
        hρIntK.mono_set inter_subset_right
      have hρInterIndicatorInt : Integrable ((Q ∩ K).indicator ρ) volume :=
        (integrable_indicator_iff (hQmeas.inter d.isCompact.isClosed.measurableSet)).mpr
          hρIntInter
      have hρKIndicatorInt : Integrable (K.indicator ρ) volume :=
        (integrable_indicator_iff d.isCompact.isClosed.measurableSet).mpr hρIntK
      have hρIndicatorLe : ∀ᵐ y ∂volume,
          (Q ∩ K).indicator ρ y ≤ K.indicator ρ y := by
        filter_upwards with y
        by_cases hy : y ∈ Q ∩ K
        · rcases hy with ⟨hyQ,hyK⟩
          simp [hyQ,hyK]
        · by_cases hk : y ∈ K
          · simp [hy, hk, (hρbound y).1]
          · simp [hy, hk]
      have hρInterIntegralLe :
          (∫ y, (Q ∩ K).indicator ρ y ∂volume) ≤
            ∫ y, K.indicator ρ y ∂volume :=
        integral_mono_ae hρInterIndicatorInt hρKIndicatorInt hρIndicatorLe
      have hρIntegralQLeK : (∫ y in Q, ρ y) ≤ ∫ y in K, ρ y := by
        calc
          _ = ∫ y in Q, K.indicator ρ y := by
            apply integral_congr_ae
            filter_upwards with y
            by_cases hy : y ∈ K <;> simp [hy, hρzeroOutsideK y]
          _ = ∫ y in Q ∩ K, ρ y := by
            rw [integral_indicator d.isCompact.isClosed.measurableSet]
            rw [Measure.restrict_restrict d.isCompact.isClosed.measurableSet,
              Set.inter_comm]
          _ = ∫ y, (Q ∩ K).indicator ρ y ∂volume := by
            rw [integral_indicator (hQmeas.inter d.isCompact.isClosed.measurableSet)]
          _ ≤ ∫ y, K.indicator ρ y ∂volume := hρInterIntegralLe
          _ = ∫ y in K, ρ y := by
            rw [integral_indicator d.isCompact.isClosed.measurableSet]
      have hρProductEq :
          (∫ y, ρ (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) =
          ∫ y in Q, ρ y := by
        calc
          _ = ∫ y, ρ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
              D b S ρ
          _ = _ := by rw [hCM]
      have hρWorkBound :
          (∫ y, ρ (y.1,y.2.val) * U y
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) ≤ C := by
        rw [hρProductEq] at hρWorkLe
        exact hρWorkLe.trans (mul_le_mul_of_nonneg_left hρIntegralQLeK
          (le_of_lt d.height_pos))
      let μ := PParabolic.FunctionSpaces.spatialMeasure D
      let τ := PParabolic.FunctionSpaces.Evolution.timeMeasure b S
      have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.initialTime hT)
          (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = τ := by
        have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
            (PParabolic.FunctionSpaces.Evolution.initialTime hT)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = Set.univ := by
          ext t
          simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
            Set.mem_ofPred_eq, Set.mem_univ,
            PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,
            PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
          constructor
          · intro _
            trivial
          · intro _
            exact ⟨t.property.1, t.property.2.le⟩
        unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        rw [hset, Measure.restrict_univ]
      have hworkIter :
          (∫ t, ∫ x, ρ (x,t) * U (x,t)
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Evolution.initialTime hT)
              (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) =
          ∫ y, ρ (y.1,y.2.val) * U y
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
        rw [hfull]
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
          (integral_prod_symm _ hρUIntST).symm
      have hinitial : (P S hT) (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 :=
        (hsolution S hT).1
      have henergyId := hEI
        (PParabolic.FunctionSpaces.Evolution.initialTime hT)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hT) (le_of_lt hT)
      simp [hinitial] at henergyId
      have hterm : 0 ≤
          ‖(P S hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      have hiterJBound :
          (∫ t, ∫ x, ‖J (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Evolution.initialTime hT)
              (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ C := by
        rw [← hworkIter] at hρWorkBound
        linarith
      have hJpowST : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
            ‖J y‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        simpa only [PParabolic.Exponent.q_toReal] using
          hJm.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have hJHsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            J (x,t) = H S hT (x,t.val) := by
        filter_upwards [hrep.2.2, hsections S hT] with t hj hh
        filter_upwards [hj.2,hh.2] with x hJ hH
        exact hJ.trans hH.symm
      have hJH : J =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S]
          (fun y => H S hT (y.1,y.2.val)) :=
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
          hJm.aestronglyMeasurable hHmemST.aestronglyMeasurable hJHsections
      have hiterJ :
          (∫ t, ∫ x, ‖J (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) =
          ∫ y, ‖J y‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
          (integral_prod_symm _ hJpowST).symm
      have hiterH :
          (∫ t, ∫ x, ‖H S hT (x,t.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) =
          ∫ y, ‖H S hT (y.1,y.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
          (integral_prod_symm _ hHpowST).symm
      have hiterEq :
          (∫ t, ∫ x, ‖J (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) =
          (∫ t, ∫ x, ‖H S hT (x,t.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) := by
        rw [hiterJ, hiterH]
        apply integral_congr_ae
        filter_upwards [hJH] with y hy
        rw [hy]
      have hiterHBound :
          (∫ t, ∫ x, ‖H S hT (x,t.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ C := by
        rw [← hiterEq]
        have hiterJBoundTime := hiterJBound
        rw [hfull] at hiterJBoundTime
        exact hiterJBoundTime
      have hfiniteH : (∫ y in Q, ‖H S hT y‖ ^ p.val) ≤ C := by
        have hrawIter :
            (∫ t, ∫ x, ‖H S hT (x,t.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure D
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) =
            ∫ y in Q, ‖H S hT y‖ ^ p.val := by
          calc
            _ = ∫ y, ‖H S hT (y.1,y.2.val)‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := hiterH
            _ = ∫ y, ‖H S hT y‖ ^ p.val
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S :=
              PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                D b S (fun y => ‖H S hT y‖ ^ p.val)
            _ = _ := by rw [hCM]
        rw [← hrawIter]
        exact hiterHBound
      have hgradAE : gradV =ᵐ[volume.restrict Q] H S hT := by
        have hgrad := hGradEq S hT
        simpa [PParabolic.spaceTimeCylinder, Q] using hgrad
      have hgradPowAE : (fun y => ‖gradV y‖ ^ p.val) =ᵐ[
          volume.restrict Q] fun y => ‖H S hT y‖ ^ p.val := by
        filter_upwards [hgradAE] with y hy
        rw [hy]
      have hgradVInt : Integrable (fun y => ‖gradV y‖ ^ p.val)
          (volume.restrict Q) := by
        exact hHpowRaw.congr hgradPowAE.symm
      have hgradVBound : (∫ y in Q, ‖gradV y‖ ^ p.val) ≤ C := by
        calc
          _ = ∫ y in Q, ‖H S hT y‖ ^ p.val := integral_congr_ae hgradPowAE
          _ ≤ C := hfiniteH
      exact ⟨hgradVInt, hgradVBound⟩
    -- The graph-gradient Poincare estimate and finite-horizon zero-trace profile
    -- gluing apply to the fixed profile when its horizon energies are uniformly bounded.
    have henergyGlobal := PParabolic.GeneralReference.integral_gradient_le_of_horizon_bounds p hD b C
      hCnonneg gradV hcoherent.1 hfiniteGradient
    have hgradMem : MemLp gradV p.q (volume.restrict Ω) := by
      apply (integrable_norm_rpow_iff hcoherent.1 p.q_ne_zero p.q_lt_top.ne).mp
      simpa only [PParabolic.Exponent.q_toReal] using henergyGlobal.1
    have hnz : NeZero n := ⟨by omega⟩
    obtain ⟨C₀, hC₀, hCbound⟩ :=
      @PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound n hnz p
        D hD hDb
    let Kprofile : ℝ≥0∞ := ENNReal.ofReal C₀ * eLpNorm gradV p.q
      (volume.restrict Ω)
    have hKprofile : Kprofile < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgradMem.eLpNorm_lt_top
    have hprofiles : ∀ S : ℝ, b < S →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          MemLp w p.q (volume.restrict (Ioo b S)) ∧
          eLpNorm w p.q (volume.restrict (Ioo b S)) ≤ Kprofile ∧
          ∀ᵐ t ∂volume.restrict (Ioo b S),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              volume.restrict D] fun x => vclip (x,t) := by
      intro S hS
      let hT : d.bottom < S := by simpa [b] using hS
      let Z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p hD :=
        fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (z S hT t)
      have hFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
          hn p hD hDb hpE (P S hT) Z (δ S hT) :=
        (hwitness S hT).toFullEnergyWitness hpE
      let classMap :=
        (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
          (hn := hn) (p := p) (ho := hD) (hb := hDb)).toContinuousLinearMap
      let wT : PParabolic.FunctionSpaces.Evolution.Time b S →
          PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => classMap (z S hT t)
      let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
        Function.extend Subtype.val wT (fun _ => 0)
      have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b S) :
          w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
      have hwclass : MemLp wT p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b S) :=
        classMap.comp_memLp' (hwitness S hT).1
      have hwMem : MemLp w p.q (volume.restrict (Ioo b S)) := by
        apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mp
        exact hwclass.ae_eq (Eventually.of_forall fun t => (hwe t).symm)
      have hrawΩ := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
        hvclipMeas hcoherentClip
      have hQΩ : D ×ˢ Ioo b S ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
      have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
          (D ×ˢ Ioo b S) vclip gradV := by
        refine ⟨(hrawΩ.1).mono_measure (Measure.restrict_mono_set volume hQΩ),
          (hrawΩ.2.1).mono_measure (Measure.restrict_mono_set volume hQΩ), ?_⟩
        intro U hU hUc s t hst hsub
        exact hrawΩ.2.2 U hU hUc s t hst (hsub.trans hQΩ)
      have hQcyl : D ×ˢ Ioo b S ⊆ PParabolic.spaceTimeCylinder D b S := by
        rintro ⟨x,t⟩ ⟨hxD,hbt,htS⟩
        exact ⟨hxD,hbt,htS⟩
      have hvVQ : v =ᵐ[volume.restrict (D ×ˢ Ioo b S)] V S hT := by
        have hvV := (hVeq S hT).filter_mono (ae_mono
          (Measure.restrict_mono_set volume hQcyl))
        simpa [PParabolic.spaceTimeCylinder] using hvV
      have hvVST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
          v (y.1,y.2.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S]
          (fun y => V S hT (y.1,y.2.val)) := by
        apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
          (P := fun y => v y = V S hT y)).mpr
        have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
            volume.restrict (D ×ˢ Ioo b S) := by
          rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
            Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hCM]
        exact hvVQ
      have hvVSlices := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        hvVST
      have hvclipQ : vclip =ᵐ[volume.restrict (D ×ˢ Ioo b S)] v :=
        hvclipAE.filter_mono (ae_mono
          (Measure.restrict_mono_set volume hQΩ))
      have hvclipST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
          vclip (y.1,y.2.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S]
          (fun y => v (y.1,y.2.val)) := by
        apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
          (P := fun y => vclip y = v y)).mpr
        have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
            volume.restrict (D ×ˢ Ioo b S) := by
          rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
            Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hCM]
        exact hvclipQ
      have hvclipSlices := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        hvclipST
      have hwval : ∀ᵐ t ∂volume.restrict (Ioo b S),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
            fun x => vclip (x,t) := by
        rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
        filter_upwards [hFull.2.2.1, hsections S hT, hvVSlices, hvclipSlices]
          with t hvalue hsection hVeq hclip
        rw [hwe t]
        change ((z S hT t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
          volume.restrict D] fun x => vclip (x,t)
        change (Z t).val.fst =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] (P S hT).interior t at hvalue
        have hvalue' : (z S hT t).scalarLp =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D] (P S hT).interior t := by
          simpa only [Z,
            PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using
            hvalue
        filter_upwards [hvalue', hsection.1, hVeq, hclip] with x hx hp hv hvclip
        exact hx.trans (hp.symm.trans (hv.symm.trans hvclip.symm))
      obtain ⟨_, hgradProfile⟩ :=
        PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
          p hD hDb vclip gradV hraw w hwMem hwval
      let ν := volume.restrict (Ioo b S)
      let Gclass : ℝ → Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
        fun t => (w t).val.snd
      have hμν : (volume.restrict D).prod ν = volume.restrict (D ×ˢ Ioo b S) := by
        dsimp [ν]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hGmeasQ : AEStronglyMeasurable gradV
          ((volume.restrict D).prod ν) := by
        rw [hμν]
        exact hcoherentClip.1.mono_measure
          (Measure.restrict_mono_set volume hQΩ)
      have hnormEq : eLpNorm gradV p.q ((volume.restrict D).prod ν) =
          eLpNorm Gclass p.q ν :=
        PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
          hGmeasQ Gclass hgradProfile
      have hbound : eLpNorm w p.q ν ≤ ENNReal.ofReal C₀ * eLpNorm Gclass p.q ν := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwMem.aestronglyMeasurable _ p.q
        exact Eventually.of_forall fun t => hCbound (w t)
      refine ⟨w, hwMem, ?_, hwval⟩
      calc
        _ ≤ ENNReal.ofReal C₀ * eLpNorm Gclass p.q ν := hbound
        _ = ENNReal.ofReal C₀ * eLpNorm gradV p.q ((volume.restrict D).prod ν) := by
          rw [hnormEq]
        _ ≤ Kprofile := by
          have hmono : eLpNorm gradV p.q ((volume.restrict D).prod ν) ≤
              eLpNorm gradV p.q (volume.restrict Ω) := by
            rw [hμν]
            exact eLpNorm_mono_measure (p := p.q) gradV
              (Measure.restrict_mono_set volume hQΩ)
          exact mul_le_mul_right hmono (ENNReal.ofReal C₀)
    obtain ⟨w, hw, hval⟩ :=
      PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
        p D hD b vclip Kprofile hKprofile hprofiles
    have hstripAverage : Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D,
          ENNReal.ofReal ((vclip (x,t))^2))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
      PParabolic.GeneralReference.tendsto_initial_average_of_zero_initial_path D b b₀ hbb₀ vclip hstripClip
    have hzero : PParabolic.GeneralReference.HasZeroReferenceValues p d.domain b vclip :=
      ⟨hvclipMeas, ⟨w, hw, hval⟩, hstripAverage⟩
    have hΩopen : IsOpen Ω := d.domain.geometry.1.prod isOpen_Ioi
    have hRiesz : PParabolic.IsRieszMeasure p Ω vclip ν := by
      refine ⟨hνloc, hνreg, gradV, hcoherentClip, ?_⟩
      intro φ
      have htimeUpper : BddAbove (Prod.snd '' tsupport φ.val) :=
        IsCompact.bddAbove_image φ.property.2.1 continuous_snd.continuousOn
      obtain ⟨Bφ, hBφ⟩ := htimeUpper
      let S := max (T₀ + 1) (Bφ + 1)
      have hT₀S : T₀ < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hbS : b < S := lt_trans d.bottom_lt_top hT₀S
      have hT : d.bottom < S := by simpa [b] using hbS
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b S
      have hQΩ : Q ⊆ Ω := fun _ hy => ⟨hy.1, hy.2.1⟩
      have hQcyl : Q ⊆ PParabolic.spaceTimeCylinder D b S := by
        rintro ⟨x,t⟩ ⟨hxD,hbt,htS⟩
        exact ⟨hxD,hbt,htS⟩
      have hKQ : K ⊆ Q := by
        intro y hy
        rcases d.subset hy with ⟨hyD,hyb,hyT⟩
        have hbc : b < y.2 := lt_trans hbb₀ (hgap y hy).1
        exact ⟨hyD,hbc,lt_trans hyT hT₀S⟩
      have hsupportQ : tsupport φ.val ⊆ Q := by
        intro y hy
        have hyΩ := φ.property.2.2 hy
        change y.1 ∈ D ∧ b < y.2 at hyΩ
        have hyB : y.2 ≤ Bφ := hBφ ⟨y,hy,rfl⟩
        have hBS : Bφ < S := by
          change Bφ < max (T₀ + 1) (Bφ + 1)
          linarith [le_max_right (T₀ + 1) (Bφ + 1)]
        exact ⟨hyΩ.1,hyΩ.2,lt_of_le_of_lt hyB hBS⟩
      let φQ : PParabolic.Analysis.smoothTestSubmodule Q :=
        ⟨φ.val,φ.property.1,φ.property.2.1,hsupportQ⟩
      have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
          volume.restrict Q := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      let hE := henergy S hT
      let Z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p hD :=
        fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (z S hT t)
      have hFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
          hn p hD hDb hpE (P S hT) Z (δ S hT) :=
        (hwitness S hT).toFullEnergyWitness hpE
      -- The forced joint-equation argument applies on an arbitrary continuation horizon.
      let f₀ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ :=
        fun y => ρ (y.1,y.2.val)
      have hf₀meas : Measurable f₀ :=
        hρmeas.comp (measurable_fst.prodMk
          (measurable_subtype_coe.comp measurable_snd))
      have hf₀ : MemLp f₀ ⊤
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) := by
        apply memLp_top_of_bound hf₀meas.aestronglyMeasurable M
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (hρbound (y.1,y.2.val)).1]
        exact (hρbound (y.1,y.2.val)).2
      have hForced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
          hn p hD hDb hpE f₀ Z (δ S hT) := by
        filter_upwards [(hwitness S hT).2.2.2.2] with t ht
        intro ψ
        simpa only [f₀,Z,
          PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht ψ
      have hshareFull : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => V S hT (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D] (P S hT).interior t ∧
          (fun x => H S hT (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D]
              ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
        filter_upwards [hsections S hT] with t ht
        exact ⟨ht.1,by simpa [Z] using ht.2⟩
      have hSigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
        hn p hD hDb hpE hT (P S hT) Z (δ S hT) hFull f₀ hf₀ hForced
        (V S hT) (H S hT) hE hshareFull φQ
      have hVIntegrable : Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (V S hT) (H S hT) φ.val)
          (volume.restrict Q) := by
        rw [← hCM]
        exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
          (h := hE) hDb φQ.property.1 φQ.property.2.1
      have hvclipV : vclip =ᵐ[volume.restrict Q] V S hT := by
        have hvclipQ := hvclipAE.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQΩ))
        have hvV := (hVeq S hT).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQcyl))
        simpa [PParabolic.spaceTimeCylinder] using hvclipQ.trans hvV
      have hgradVQ : gradV =ᵐ[volume.restrict Q] H S hT := by
        have h := (hGradEq S hT).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQcyl))
        simpa [PParabolic.spaceTimeCylinder] using h
      have hCongruent : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          vclip gradV φ.val =ᵐ[volume.restrict Q]
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V S hT) (H S hT) φ.val := by
        filter_upwards [hvclipV,hgradVQ] with y hv hgrad
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hv,hgrad]
      have hVIntegrable' : Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p vclip gradV φ.val)
          (volume.restrict Q) := hVIntegrable.congr hCongruent.symm
      have hSignedSubtype :
          (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V S hT) (H S hT) φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
            f₀ y * φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
        calc
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
              -V S hT (y.1,y.2.val) *
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (y.1,y.2.val) +
                inner ℝ (PParabolic.Equation.pFlux p (H S hT (y.1,y.2.val)))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (y.1,y.2.val))
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
                apply integral_congr_ae
                filter_upwards with y
                rfl
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
              f₀ y * φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := by
                simpa only [f₀] using hSigned
      have hSignedRaw :
          (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (V S hT) (H S hT) φ.val y) = ∫ y in Q, ρ y * φ.val y := by
        calc
          _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V S hT) (H S hT) φ.val y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S := by rw [hCM]
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (V S hT) (H S hT) φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S :=
                (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                  D b S _).symm
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
              f₀ y * φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S := hSignedSubtype
          _ = ∫ y, ρ y * φ.val y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S := by
                simpa only [f₀] using
                  PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                    D b S (fun y => ρ y * φ.val y)
          _ = ∫ y in Q, ρ y * φ.val y := by rw [hCM]
      have hweakSupport : Function.support
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p vclip gradV φ.val) ⊆ Q := by
        intro y hy
        by_contra hnot
        exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p vclip gradV φ.val (fun hs => hnot (hsupportQ hs)))
      have hweakIntegrable : Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p vclip gradV φ.val) volume :=
        (integrableOn_iff_integrable_of_support_subset hweakSupport).mp hVIntegrable'
      have hweakIntegrableΩ : Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p vclip gradV φ.val)
          (volume.restrict Ω) := hweakIntegrable.mono_measure Measure.restrict_le_self
      have hweakIntegralΩQ :
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            vclip gradV φ.val y) =
          ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            vclip gradV φ.val y := by
        calc
          _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              vclip gradV φ.val y ∂volume :=
                setIntegral_eq_integral_of_forall_compl_eq_zero (by
                  intro y hy
                  apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
                  intro hs
                  exact hy (hQΩ (hsupportQ hs)))
          _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (by
                intro y hy
                apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
                intro hs
                exact hy (hsupportQ hs))).symm
      have hweakPair :
          (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            vclip gradV φ.val y) = ∫ y in Q, ρ y * φ.val y := by
        calc
          _ = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V S hT) (H S hT) φ.val y := integral_congr_ae hCongruent
          _ = _ := hSignedRaw
      have hρPairAE : (fun y => ρ y * φ.val y) =ᵐ[volume]
          (fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y) := by
        filter_upwards [hρae] with y hy
        change g y = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity
          d.compactSet f y at hy
        change g y * φ.val y =
          PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity
            d.compactSet f y * φ.val y
        exact congrArg (fun r : ℝ => r * φ.val y) hy
      have hsourceIndicator :
          (fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y) =
            fun y => K.indicator (fun z => f z * φ.val z) y := by
        funext y
        by_cases hy : y ∈ K <;>
          simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hy]
      have hsourcePair : (∫ y in Q, ρ y * φ.val y) =
          ∫ y in K, f y * φ.val y := by
        have hρzeroPair : ∀ y, y ∉ K → ρ y * φ.val y = 0 := by
          intro y hy
          rw [hρzeroOutsideK y hy, zero_mul]
        calc
          _ = ∫ y, ρ y * φ.val y ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (by
              intro y hy
              apply hρzeroPair y
              intro hyK
              exact hy (hKQ hyK))
          _ = ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y *
              φ.val y ∂volume := integral_congr_ae hρPairAE
          _ = ∫ y, K.indicator (fun z => f z * φ.val z) y ∂volume := by rw [hsourceIndicator]
          _ = ∫ y in K, f y * φ.val y := by
            rw [integral_indicator d.isCompact.isClosed.measurableSet]
      have hνφ := hνpair φ
      refine ⟨hweakIntegrableΩ, ?_⟩
      calc
        _ = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              vclip gradV φ.val y := hweakIntegralΩQ
        _ = ∫ y in Q, ρ y * φ.val y := hweakPair
        _ = ∫ y in K, f y * φ.val y := hsourcePair
        _ = ∫ z : Ω, φ.val z.val ∂ν := hνφ.2.2.symm
    refine ⟨vclip,gradV,hvclipMeas,hvclipPointwise,hlocalClip,hcoherentClip,hzero,?_⟩
    refine ⟨hΩopen,vclip,?_,hRiesz⟩
    intro y
    rfl

end PParabolic.Internal.TierC.SourceRestriction

end
