/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Capacity.SourceRestriction.AdmissibleMassBound
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The source restriction estimate for admissible profiles. (manuscript, `s:source-restriction`) -/
theorem source_restriction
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
    (hf0 : ∀ᵐ z ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ z in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z in PParabolic.GeneralReference.cylinder A, f z * φ.val z) :
    (∫ z in d.compactSet, f z) ≤
      (PParabolic.GeneralReference.parabolicCapacity hn p hp d).toReal := by
  exact PParabolic.Internal.TierC.SourceRestriction.admissible_mass_bound hn p hp A d hsub u f G hu hf hf0 hub heq

end PParabolic.Internal.TierC

end
