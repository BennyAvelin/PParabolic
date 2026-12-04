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

/-- Any open reference G is admitted, including the whole space. -/
def ellipticCapacity {n : ℕ} (p : Exponent) (_hp : 2 < p.val)
    (G : Set (Space n)) (_hG : IsOpen G)
    (H : Set (Space n)) (_hH : IsCompact H) (_hHG : H ⊆ G) : ℝ≥0∞ :=
  ⨅ φ : {f : Space n → ℝ // ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ G ∧ ∀ x ∈ H, 1 ≤ f x},
    ∫⁻ x in G, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient φ.val x‖ ^ p.val

end PParabolic.GeneralReference
