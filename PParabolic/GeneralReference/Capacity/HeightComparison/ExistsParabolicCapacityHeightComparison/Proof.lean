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
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ScaleBackCommonConstant

/-! Proof of the parabolic capacity height-comparison theorem. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- A single positive constant gives both height bounds on every general-reference domain. -/
theorem exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : GeneralReference.CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : GeneralReference.CapacityDatum n :=
        {d with height := h, height_pos := hh}
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal := by
  exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.scale_back_common_constant hn p hp

end PParabolic.Internal.TierC

end
