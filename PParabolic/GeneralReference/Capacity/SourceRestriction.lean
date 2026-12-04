-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder

public import PParabolic.GeneralReference.Capacity.SourceRestriction.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- C5: restriction of a bounded nonnegative source between arbitrary reference cylinders. -/
theorem source_restriction
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (A : ReferenceCylinder n) (d : CapacityDatum n)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder A)
    (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict (cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : Analysis.smoothTestSubmodule (cylinder A),
      (∫ z in cylinder A, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in cylinder A, f z * φ.val z) :
    (∫ z in d.compactSet, f z) ≤ (parabolicCapacity hn p hp d).toReal :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.source_restriction (heq := heq) (hub := hub) (hf0 := hf0) (hf := hf) (hu := hu) (hsub := hsub) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
