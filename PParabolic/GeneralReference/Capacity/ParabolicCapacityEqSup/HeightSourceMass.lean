/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure

/-! # Height source mass

Compact support and finite mass bounds for source profiles in the fixed-height
parabolic-capacity comparison.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup


private theorem source_energy_mass_compact_finite {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ sourceFiniteProfileClass p d) :
    ν (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
  have hlocal : IsLocallyFiniteMeasure ν :=
    ((PParabolic.Internal.TierC.ParabolicCapacityEqSup.source_finite_profile_class hn p hp d ν u).mp hA).1
  have hKΩ : d.compactSet ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  let f : d.compactSet → GeneralReference.continuation d.domain d.bottom :=
    fun z => ⟨z.val, hKΩ z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = Subtype.val ⁻¹' d.compactSet := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet :
      Set (GeneralReference.continuation d.domain d.bottom)) := by
    rw [← hrange]
    exact @isCompact_range _ _ inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  have hcompactFinite : IsFiniteMeasureOnCompacts ν :=
    @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ ν hlocal
  exact @IsCompact.measure_lt_top _ _ _ ν hcompactFinite _ hcompact

/-- Compactly supported source mass and capped smooth-test
bound, with the source pair unchanged. -/
theorem source_mass_eq_compact_and_capped_test_bound {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ sourceFiniteProfileClass p d) :
    ν univ = ν (Subtype.val ⁻¹' d.compactSet) ∧ ν univ < ⊤ ∧
      ∀ φ : Analysis.smoothTestSubmodule
          (GeneralReference.continuation d.domain d.bottom),
        (∀ z, 0 ≤ φ.val z ∧ φ.val z ≤ d.height) →
        Integrable (fun z : GeneralReference.continuation d.domain d.bottom =>
          φ.val z.val) ν ∧
        (∫ z : GeneralReference.continuation d.domain d.bottom, φ.val z.val ∂ν) ≤
          d.height * (ν (Subtype.val ⁻¹' d.compactSet)).toReal := by
  rcases (PParabolic.Internal.TierC.ParabolicCapacityEqSup.source_finite_profile_class hn p hp d ν u).mp hA with
    ⟨hνlocal, hνregular, hsupport, _hbound, _hlocalSobolev,
      ⟨_G, _hcoherent, _hsource, _htrace, _hprofiles⟩⟩
  let hνlocal' : IsLocallyFiniteMeasure ν := hνlocal
  let hνregular' : Measure.Regular ν := hνregular
  have hcompactFinite := source_energy_mass_compact_finite hn p hp d ν u hA
  have hmass : ν (Subtype.val ⁻¹' d.compactSet) = ν univ := by
    have hsupportAE : ∀ᵐ z ∂ν, z ∈ ν.support :=
      @Measure.support_mem_ae_of_regular
        (GeneralReference.continuation d.domain d.bottom) inferInstance inferInstance ν
        hνregular'
    apply measure_congr
    filter_upwards [hsupportAE] with z hz
    exact propext (iff_of_true (hsupport hz) (mem_univ z))
  have hunivFinite : ν univ < ⊤ := hmass.symm ▸ hcompactFinite
  refine ⟨hmass.symm, hunivFinite, ?_⟩
  intro φ hφ
  have hφint : Integrable (fun z : GeneralReference.continuation d.domain d.bottom =>
      φ.val z.val) ν :=
    @Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
      n (GeneralReference.continuation d.domain d.bottom) ν hνlocal' φ
  have hfiniteInst : IsFiniteMeasure ν := ⟨hunivFinite⟩
  have hconst : Integrable (fun _ : GeneralReference.continuation d.domain d.bottom =>
      d.height) ν := (integrable_const_iff).2 (Or.inr hfiniteInst)
  have hboundAE : (fun z : GeneralReference.continuation d.domain d.bottom => φ.val z.val) ≤ᵐ[ν]
      fun _ => d.height := ae_of_all _ fun z => (hφ z).2
  have hmono := integral_mono_ae hφint hconst hboundAE
  have hconstIntegral :
      (∫ z : GeneralReference.continuation d.domain d.bottom, d.height ∂ν) =
        d.height * (ν univ).toReal := by
    simp only [integral_const, Measure.real, smul_eq_mul, mul_comm]
  refine ⟨hφint, ?_⟩
  calc
    (∫ z : GeneralReference.continuation d.domain d.bottom, φ.val z.val ∂ν) ≤
        ∫ z : GeneralReference.continuation d.domain d.bottom, d.height ∂ν := hmono
    _ = d.height * (ν univ).toReal := hconstIntegral
    _ = d.height * (ν (Subtype.val ⁻¹' d.compactSet)).toReal := by rw [hmass]


end PParabolic.Internal.TierC.ParabolicCapacityEqSup
