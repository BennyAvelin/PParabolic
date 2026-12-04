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
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.Balayage

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem _root_.PParabolic.Internal.TierC.obstaclePotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (v : continuation D b → ℝ) :
    (∀ z, (v z : EReal) = balayage p D b ψ z) ↔
      v = obstaclePotential hn p hp D b ψ := by
  constructor
  · intro hv
    exact (existsUnique_obstaclePotential hn p hp D b ψ).unique hv
      (Classical.choose_spec (existsUnique_obstaclePotential hn p hp D b ψ).exists)
  · intro hv
    rw [hv]
    exact Classical.choose_spec (existsUnique_obstaclePotential hn p hp D b ψ).exists

end PParabolic.GeneralReference
