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
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open PParabolic.GeneralReference

namespace PParabolic.Internal.TierC

/-- The literal balayage has one
real-valued representative on the continuation. (manuscript, `def:reduction`) (manuscript, `subsec:capacity-foundations`) -/
theorem existsUnique_obstaclePotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! v : PParabolic.GeneralReference.continuation D b → ℝ,
      ∀ z, (v z : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := by
  obtain ⟨u, hu⟩ := PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  refine ⟨fun z => u z.val, ?_, ?_⟩
  · intro z
    exact hu.1 z
  · intro v hv
    funext z
    apply EReal.coe_injective
    exact (hv z).trans (hu.1 z).symm

end PParabolic.Internal.TierC
