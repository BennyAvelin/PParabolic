/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.IsReferenceDomain
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation

/-! Comparator challenge declarations for ReferenceExistence. -/

@[expose] public section

namespace PParabolic.Comparator.ReferenceExistence
end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.isReferenceDomain_euclideanBall {n : ℕ} (R : ℝ) (hR : 0 < R) :
    IsReferenceDomain (euclideanBall (n := n) R) := by sorry

end challenge_001

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_obstaclePotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! v : continuation D b → ℝ,
      ∀ z, (v z : EReal) = balayage p D b ψ z := by sorry

end challenge_002

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_continuationPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d) z := by sorry

end challenge_003

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_capacitaryPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! v : cylinder d.toReferenceCylinder → ℝ,
      ∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩ := by sorry

end challenge_004

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_obstacleMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! μ : Measure (continuation D b),
      IsPotentialRieszMeasure p (continuation D b) (balayage p D b ψ) μ := by sorry

end challenge_005

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_continuationMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! μ : Measure (continuation d.domain d.bottom),
      IsPotentialRieszMeasure p (continuation d.domain d.bottom)
        (balayage p d.domain d.bottom (compactObstacle d)) μ := by sorry

end challenge_006

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.existsUnique_capacitaryMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! μ : Measure (cylinder d.toReferenceCylinder),
      IsPotentialRieszMeasure p (cylinder d.toReferenceCylinder)
        (fun z => balayage p d.domain d.bottom (compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩) μ := by sorry

end challenge_007

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.balayage_properties {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      IsSuperparabolic p (continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (continuation D b) u ∧
      (∀ z ∈ continuation D b, 0 ≤ u z) ∧
      (∀ a : ℝ, (∀ z, ψ.function z ≤ a) → ∀ z ∈ continuation D b, u z ≤ a) ∧
      HasZeroReferenceValues p D b u ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder D.carrier b (b+ε), u z = 0) ∧
      IsPParabolic p (continuation D b \ tsupport ψ.function) u := by sorry

end challenge_008

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.balayage_continuousOn {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (hψ : Continuous ψ.function) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      ContinuousOn u (continuation D b) := by sorry

end challenge_009

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence

namespace PParabolic.GeneralReference

section challenge_010

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceExistence.balayage_lateral_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      (∀ x ∈ frontier D.carrier, ∀ t : ℝ, b < t →
        Tendsto u (𝓝[continuation D b] (x,t)) (𝓝 0)) := by sorry

end challenge_010

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceExistence

end PParabolic.Comparator.ReferenceExistence
