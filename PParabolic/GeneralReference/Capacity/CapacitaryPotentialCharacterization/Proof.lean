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
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem _root_.PParabolic.Internal.TierC.capacitaryPotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (v : cylinder d.toReferenceCylinder → ℝ) :
    (∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d)
      ⟨z.val, z.property.1, z.property.2.1⟩) ↔ v = capacitaryPotential hn p hp d := by
  constructor
  · intro hv
    exact (existsUnique_capacitaryPotential hn p hp d).unique hv
      (Classical.choose_spec (existsUnique_capacitaryPotential hn p hp d).exists)
  · intro hv
    rw [hv]
    exact Classical.choose_spec (existsUnique_capacitaryPotential hn p hp d).exists

end PParabolic.GeneralReference
