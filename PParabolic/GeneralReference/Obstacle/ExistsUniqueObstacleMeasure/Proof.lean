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
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open PParabolic.GeneralReference
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The balayage on a
reference-domain continuation has one full Riesz measure. (manuscript, `def:riesz-measure`) (manuscript, `def:reduction`) (manuscript, `subsec:capacity-foundations`) -/
theorem existsUnique_obstacleMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! μ : Measure (continuation D b),
      IsPotentialRieszMeasure p (continuation D b)
        (PParabolic.GeneralReference.balayage p D b ψ) μ := by
  let U : Set (PParabolic.Space n × ℝ) := continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  obtain ⟨u, hu⟩ := PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  have hweak : PParabolic.IsWeakSupersolution p U u := hu.2.2.1
  obtain ⟨μ, hμ, hμuniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU u hweak
  have hpotential (ν : Measure U) (hν : PParabolic.IsRieszMeasure p U u ν) :
      IsPotentialRieszMeasure p U
        (fun z => PParabolic.GeneralReference.balayage p D b ψ z) ν := by
    exact ⟨hU, u, hu.1, hν⟩
  refine ⟨μ, hpotential μ hμ, ?_⟩
  intro ν hν
  obtain ⟨_hUν, v, hv, hνRiesz⟩ := hν
  have hEq : EqOn v u U := by
    intro z hz
    apply EReal.coe_injective
    calc
      (v z : EReal) = PParabolic.GeneralReference.balayage p D b ψ ⟨z, hz⟩ :=
        hv ⟨z, hz⟩
      _ = (u z : EReal) := (hu.1 ⟨z, hz⟩).symm
  have hνRiesz' := PParabolic.IsRieszMeasure.congr_on p U hU v u hEq ν hνRiesz
  exact hμuniq ν hνRiesz'

end PParabolic.Internal.TierC
