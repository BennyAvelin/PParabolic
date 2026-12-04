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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureOfBall.RieszAdapter
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.OfBall

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- Compatibility of the selected finite Riesz measures on a centered ball follows after pushing both measures to the ambient space-time. (manuscript, `def:riesz-measure`) (manuscript, `def:parabolic-capacity`) -/
theorem capacitaryMeasure_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    Measure.map (Subtype.val : GeneralReference.cylinder (GeneralReference.ofBall d).toReferenceCylinder → Space n × ℝ)
      (GeneralReference.capacitaryMeasure hn p hp (GeneralReference.ofBall d)) =
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → Space n × ℝ)
      (PParabolic.capacitaryMeasure hn p hp d) := by
  let d' := GeneralReference.ofBall d
  have hpotential :=
    (GeneralReference.capacitaryPotential_characterization hn p hp d'
      (GeneralReference.capacitaryPotential hn p hp d')).2 rfl
  have hold : GeneralReference.IsPotentialRieszMeasure p (GeneralReference.cylinder d'.toReferenceCylinder)
      (fun z => GeneralReference.balayage p d'.domain d'.bottom
        (GeneralReference.compactObstacle d') ⟨z.val, z.property.1, z.property.2.1⟩)
      (PParabolic.capacitaryMeasure hn p hp d) := by
    rcases PParabolic.Internal.TierC.CapacitaryMeasureOfBall.old_measure_riesz_adapter hn p hp d with ⟨hopen, u, hu, hRiesz⟩
    exact ⟨hopen, u, fun z => (hu z).trans (hpotential z), hRiesz⟩
  have hmeasure : PParabolic.capacitaryMeasure hn p hp d =
      GeneralReference.capacitaryMeasure hn p hp d' :=
    (GeneralReference.capacitaryMeasure_characterization hn p hp d'
      (PParabolic.capacitaryMeasure hn p hp d)).mp hold
  rw [hmeasure]
  rfl

end PParabolic.Internal.TierC
