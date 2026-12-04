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
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- Global zero lateral energy and the nonnegative averaged initial condition. -/
def HasZeroReferenceValues {n : ℕ} (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (continuation D b)) ∧
  (∃ w : ℝ → SobolevZero p D.geometry.1,
    MemLp w p.q (volume.restrict (Ioi b)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        fun x => u (x,t)) ∧
  Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
    ∫⁻ t in Ioo b (b+δ), ∫⁻ x in D.carrier, ENNReal.ofReal ((u (x,t))^2))
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞))

end PParabolic.GeneralReference
