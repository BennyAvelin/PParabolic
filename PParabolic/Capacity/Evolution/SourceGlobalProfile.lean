/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.Equation.Weak.LocalSobolevCoherence

/-! Global source data restricted to finite evolution horizons. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Capacity.Internal

/-- (manuscript, `def:parabolic-capacity`): For each source and each of its actual
witnesses, expose its support/Radon and weak-source data, and restrict the same
 global zero-trace profile to every finite future horizon. This does not assert the strong initial trace.
-/
theorem source_profiles_of_global_memLp {n : ℕ}
    (_hn : 2 ≤ n) (p : Exponent) (_hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (hν : ν ∈ GeneralReference.admissibleSources p d) :
    ∀ u : Space n × ℝ → ℝ,
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ u z ∧ u z ≤ d.height) →
      IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) u →
      IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) u ν →
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom u →
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          0 ≤ u z.val ∧ u z.val ≤ d.height) ∧
        Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (GeneralReference.continuation d.domain d.bottom) u ∧
        (∃ G : Space n × ℝ → HilbertVec n,
          Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (GeneralReference.continuation d.domain d.bottom) u G ∧
          ∀ φ : Analysis.smoothTestSubmodule
              (GeneralReference.continuation d.domain d.bottom),
            Integrable
              (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
              (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
            Integrable
              (fun z : GeneralReference.continuation d.domain d.bottom => φ.val z.val) ν ∧
            (∫ z in GeneralReference.continuation d.domain d.bottom,
              Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
              ∫ z : GeneralReference.continuation d.domain d.bottom,
                φ.val z.val ∂ν) ∧
        (∃ w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
          MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
            ((w t).val.fst : Space n → ℝ) =ᵐ[
              FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => u (x, t)) ∧
          ∀ T : ℝ, ∀ _hbt : d.bottom < T,
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : Space n → ℝ) =ᵐ[
                FunctionSpaces.spatialMeasure d.domain.carrier]
                fun x => u (x, t)) := by
  intro u hbound hweak hriesz hzero
  change ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧ _ at hν
  rcases hν with ⟨hsupport, _hexists⟩
  rcases hriesz with ⟨hloc, hregular, G, hG, htests⟩
  rcases hzero with ⟨_hmeas, ⟨w, hwGlobal, hwValue⟩, _haverage⟩
  refine ⟨hloc, hregular, hsupport, ?_, hweak.1, ?_, ?_⟩
  · intro z
    exact hbound z.val z.property
  · refine ⟨G, hG, ?_⟩
    intro φ
    refine ⟨(htests φ).1,
      @Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
        n (GeneralReference.continuation d.domain d.bottom) ν hloc φ,
      (htests φ).2⟩
  · refine ⟨w, hwGlobal, hwValue, ?_⟩
    intro T hbt
    have hwFinite : MemLp w p.q (volume.restrict (Ioo d.bottom T)) := by
      exact hwGlobal.mono_measure
        (Measure.restrict_mono (by intro t ht; exact ht.1) le_rfl)
    have hwValueFinite : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        ((w t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure d.domain.carrier] fun x => u (x, t) :=
      ae_restrict_of_ae_restrict_of_subset
        (by intro t ht; exact ht.1) hwValue
    exact ⟨hwFinite, hwValueFinite⟩

end PParabolic.Capacity.Internal
