/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.SourceContracts
import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Uniqueness of locally finite measures from compact smooth test integrals. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure
open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported
/-- The explicit penalty-reaction density
measure on the continuation carrier. -/
def nonnegDensityMeasure {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (r : Ω → ℝ) : Measure Ω :=
  (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume).withDensity
    (fun z => ENNReal.ofReal (r z))

/-- Smooth source identities determine the
actual continuous-density measure by Riesz–Markov uniqueness. -/
theorem eq_withDensity_of_integral_smoothTest_eq
    {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (hΩ : IsOpen Ω)
    (μ : Measure Ω) (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (r : Ω → ℝ) (hr : Continuous r) (hr0 : ∀ z, 0 ≤ r z)
    (hbase : IsLocallyFiniteMeasure
      (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume))
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ z : Ω, r z * φ.val z.val
        ∂Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume) =
        ∫ z : Ω, φ.val z.val ∂μ) :
    μ = (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume).withDensity
      (fun z => ENNReal.ofReal (r z)) := by
  classical
  let base : Measure Ω :=
    Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume
  let ρ : Measure Ω := base.withDensity (fun z => ENNReal.ofReal (r z))
  haveI : IsLocallyFiniteMeasure base := hbase
  have hρloc : IsLocallyFiniteMeasure ρ := by
    exact IsLocallyFiniteMeasure.withDensity_ofReal hr
  haveI : IsLocallyFiniteMeasure ρ := hρloc
  haveI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hρreg : Measure.Regular ρ := by
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ρ
  haveI : IsLocallyFiniteMeasure μ := hμloc
  haveI : Measure.Regular μ := hμreg
  haveI : Measure.Regular ρ := hρreg
  have hρsource (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z : Ω, φ.val z.val ∂ρ) =
        ∫ z : Ω, r z * φ.val z.val ∂base := by
    calc
      (∫ z : Ω, φ.val z.val ∂ρ) =
          ∫ z : Ω, φ.val z.val
            ∂base.withDensity (fun z => ENNReal.ofReal (r z)) := rfl
      _ = ∫ z : Ω, (ENNReal.ofReal (r z)).toReal • φ.val z.val ∂base :=
        integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp hr.measurable)
          (Eventually.of_forall fun z => ENNReal.ofReal_lt_top) _
      _ = ∫ z : Ω, r z * φ.val z.val ∂base := by
        congr 1
        funext z
        rw [ENNReal.toReal_ofReal (hr0 z)]
        simp [smul_eq_mul]
  let T : PParabolic.Analysis.smoothTestSubmodule Ω →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ z : Ω, φ.val z.val ∂μ
      map_add' := by
        intro φ ψ
        change (∫ z : Ω, (φ.val z.val + ψ.val z.val) ∂μ) = _
        rw [integral_add (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ) (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ ψ)]
      map_smul' := by
        intro a φ
        change (∫ z : Ω, (a • φ.val z.val) ∂μ) = _
        simpa using (integral_smul a (fun z : Ω => φ.val z.val)) }
  have hTpos : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∀ z, 0 ≤ φ.val z) → 0 ≤ T φ := by
    intro φ hφ
    apply integral_nonneg
    intro z
    exact hφ z.val
  have hTμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      T φ = ∫ z : Ω, φ.val z.val ∂μ := fun _ => rfl
  have hTρ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      T φ = ∫ z : Ω, φ.val z.val ∂ρ := by
    intro φ
    rw [hρsource φ]
    exact (hsource φ).symm
  obtain ⟨ρ', hρ', hρuniq⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.existsUnique_regularMeasure_continuous_extension
      hΩ T hTpos
  have hμ' : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ f : C_c(Ω, ℝ),
        PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension
          T hTpos hΩ f = ∫ z : Ω, f z ∂μ := by
    refine ⟨hμloc, hμreg, ?_⟩
    intro f
    exact PParabolic.Analysis.Internal.PotentialTheory.competitor_continuous_agreement_source
      hΩ T hTpos μ hTμ f
  have hρ'prop : IsLocallyFiniteMeasure ρ ∧ Measure.Regular ρ ∧
      ∀ f : C_c(Ω, ℝ),
        PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension
          T hTpos hΩ f = ∫ z : Ω, f z ∂ρ := by
    refine ⟨hρloc, hρreg, ?_⟩
    intro f
    exact PParabolic.Analysis.Internal.PotentialTheory.competitor_continuous_agreement_source
      hΩ T hTpos ρ hTρ f
  have hμeq : μ = ρ' := hρuniq μ hμ'
  have hρeq : ρ = ρ' := hρuniq ρ hρ'prop
  exact hμeq.trans hρeq.symm
end PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure

end
