/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.PotentialTheory

/-- Integrability of smooth tests makes a positive measure on an open
space-time set locally finite and regular. -/
private theorem locallyFinite_regular_of_smooth_test_integrable {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (μ : Measure U)
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, Integrable (fun z : U => φ.val z.val) μ) :
    IsLocallyFiniteMeasure μ ∧ Measure.Regular μ := by
  have hloc : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨χ,_hχrange,hχone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU isCompact_singleton
      (singleton_subset_iff.mpr x.property)
    have hnear : ∀ᶠ z : U in 𝓝 x, χ.val z.val = 1 := by
      have h : ∀ᶠ z in 𝓝 x.val, χ.val z = 1 := by
        simpa only [nhdsSet_singleton] using hχone
      exact continuous_subtype_val.continuousAt.tendsto.eventually h
    refine ⟨{z : U | (1 : ℝ) ≤ χ.val z.val}, ?_, ?_⟩
    · filter_upwards [hnear] with z hz
      exact le_of_eq hz.symm
    · exact (hμ χ).measure_ge_lt_top (by norm_num : (0 : ℝ) < 1)
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  let : IsLocallyFiniteMeasure μ := hloc
  exact ⟨hloc, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩
end Wiener.PotentialTheory

namespace Wiener.PotentialTheory
open Wiener.LocalEnergy.Weak Wiener.Capacity
/-- Equality of a regular weak Riesz measure and another measure whose smooth
source tests are integrable and satisfy the same weak equation. -/
theorem _root_.PParabolic.Capacity.Internal.PotentialTheory.weakRieszMeasure_eq_of_test_integrable {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (μ ν : Measure U) (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (F G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u F) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ) (volume.restrict U) ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ z) = ∫ z : U, φ.val z.val ∂μ)
    (hν : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
      Integrable (fun z : U => φ.val z.val) ν ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂ν) :
    ν = μ := by
  obtain ⟨hνloc,hνreg⟩ := Wiener.PotentialTheory.locallyFinite_regular_of_smooth_test_integrable U hU ν (fun φ => (hν φ).2.1)
  obtain ⟨ρ,_hρ,hunique⟩ := PParabolic.existsUnique_rieszMeasure p U hU u hu
  exact (hunique ν ⟨hνloc,hνreg,G,hG,fun φ => ⟨(hν φ).1,(hν φ).2.2⟩⟩).trans
    (hunique μ ⟨hμloc,hμreg,F,hF,hμ⟩).symm
end Wiener.PotentialTheory
