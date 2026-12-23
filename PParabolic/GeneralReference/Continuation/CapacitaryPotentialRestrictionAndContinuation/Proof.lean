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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Capacity.Capacity.CompactFormulaRestriction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PParabolic.Internal.TierC

/-- In dimension at least two and the Wiener exponent range, the finite-cylinder potential is the
restriction of the compact-obstacle balayage on the continuation (forthcoming revision of arXiv:2610.26466,
`def:reduction`, `subsec:capacity-foundations`). One real representative on the continuation
takes values between zero and the obstacle height, has zero reference values and solves the
homogeneous equation off the compact set and after the top time. -/
theorem capacitaryPotential_restriction_and_continuation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    (∀ z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
      PParabolic.GeneralReference.capacitaryPotential hn p hp d z =
        PParabolic.GeneralReference.continuationPotential hn p hp d
          ⟨z.val, z.property.1, z.property.2.1⟩) ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation d.domain d.bottom,
        u z.val = PParabolic.GeneralReference.continuationPotential hn p hp d z) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p d.domain d.bottom u ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation d.domain d.bottom,
        0 ≤ u z ∧ u z ≤ d.height) ∧
      PParabolic.IsPParabolic p
        (PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet) u ∧
      PParabolic.IsPParabolic p (d.domain.carrier ×ˢ Set.Ioi d.top) u := by
  constructor
  · exact PParabolic.GeneralReference.capacitaryPotential_eq_continuationPotential_on_cylinder hn p hp d
  · obtain ⟨_, _, u, hu, _, _, hnonneg, hbound, hzero, _, _, hoff, htop⟩ :=
      PParabolic.GeneralReference.compactObstacle_support_and_continuation_tail hn p hp d
    have huFormula :
        (fun z : PParabolic.GeneralReference.continuation d.domain d.bottom => u z.val) =
          PParabolic.GeneralReference.continuationPotential hn p hp d := by
      apply (PParabolic.GeneralReference.continuationPotential_characterization
        hn p hp d (fun z => u z.val)).mp
      exact hu
    have hheight : ∀ z : PParabolic.Space n × ℝ,
        (PParabolic.GeneralReference.compactObstacle d).function z ≤ d.height := by
      intro z
      by_cases hz : z ∈ d.compactSet <;>
        simp [PParabolic.GeneralReference.compactObstacle, hz, d.height_pos.le]
    refine ⟨u, ?_, hzero, ?_, hoff, htop⟩
    · intro z
      exact congrFun huFormula z
    · intro z hz
      exact ⟨hnonneg z hz, hbound d.height hheight z hz⟩

end PParabolic.Internal.TierC

end
