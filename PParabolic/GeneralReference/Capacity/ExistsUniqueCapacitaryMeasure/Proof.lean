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
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence

/-! The theorem proves uniqueness on the finite open reference cylinder by restricting the bounded weak realization from the continuation. (manuscript, `def:riesz-measure`) (manuscript, `def:reduction`) (manuscript, `subsec:capacity-foundations`) (manuscript, `def:parabolic-capacity`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

theorem existsUnique_capacitaryMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n) :
    ∃! μ : Measure (GeneralReference.cylinder d.toReferenceCylinder),
      GeneralReference.IsPotentialRieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
        (fun z => GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩) μ := by
  classical
  have hcontOpen : IsOpen (GeneralReference.continuation d.domain d.bottom) := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hQopen : IsOpen (GeneralReference.cylinder d.toReferenceCylinder) := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.toReferenceCylinder.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hQsub : GeneralReference.cylinder d.toReferenceCylinder ⊆
      GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2 ∧ z.2 < d.toReferenceCylinder.top at hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  obtain ⟨u, hu, _hsuper, hweak, _hnonneg, _hbounded⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp d.domain d.bottom (GeneralReference.compactObstacle d)
  have hweakQ := PParabolic.IsWeakSupersolution.restrict_open p
    (GeneralReference.continuation d.domain d.bottom)
    (GeneralReference.cylinder d.toReferenceCylinder) hcontOpen hQopen hQsub u hweak
  let μ := PParabolic.rieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
    hQopen u hweakQ
  have hμRiesz : PParabolic.IsRieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
      u μ := PParabolic.rieszMeasure_spec p (GeneralReference.cylinder d.toReferenceCylinder)
        hQopen u hweakQ
  have hpotential :
      GeneralReference.IsPotentialRieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
        (fun z => GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩) μ := by
    refine ⟨hQopen, u, ?_, hμRiesz⟩
    intro z
    exact hu ⟨z.val, hQsub z.property⟩
  refine ⟨μ, hpotential, ?_⟩
  intro ν hν
  exact (PParabolic.GeneralReference.IsPotentialRieszMeasure.measure_eq p (GeneralReference.cylinder d.toReferenceCylinder)
    (fun z => GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
      ⟨z.val, z.property.1, z.property.2.1⟩) μ ν hpotential hν).symm

end PParabolic.Internal.TierC
