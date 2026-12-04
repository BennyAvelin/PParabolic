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

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- The full Radon/distributional property, with an unchosen ambient representative. -/
def IsPotentialRieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (v : U → EReal) (μ : Measure U) : Prop :=
  IsOpen U ∧ ∃ u : Space n × ℝ → ℝ,
    (∀ z : U, (u z.val : EReal) = v z) ∧ IsRieszMeasure p U u μ

end PParabolic.GeneralReference
