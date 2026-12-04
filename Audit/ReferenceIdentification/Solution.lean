/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureOfBall
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall
public import PParabolic.GeneralReference.Capacity.EllipticCapacityLtTop
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialOfBall
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageOfBall
public import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization
public import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.Reference.ExistsEqOfBall
public import PParabolic.GeneralReference.ReferenceCylinder

/-! Comparator solution declarations for ReferenceIdentification. -/

@[expose] public section

namespace PParabolic.Comparator.ReferenceIdentification
end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.ellipticCapacity_lt_top {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (G : Set (Space n)) (hG : IsOpen G)
    (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    ellipticCapacity p hp G hG H hH hHG < ⊤ := by
  first | exact PParabolic.GeneralReference.ellipticCapacity_lt_top | (apply PParabolic.GeneralReference.ellipticCapacity_lt_top; all_goals assumption)

end solution_001

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.obstaclePotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (v : continuation D b → ℝ) :
    (∀ z, (v z : EReal) = balayage p D b ψ z) ↔
      v = obstaclePotential hn p hp D b ψ := by
  first | exact PParabolic.GeneralReference.obstaclePotential_characterization | (apply PParabolic.GeneralReference.obstaclePotential_characterization; all_goals assumption)

end solution_002

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.balayage_ofBall {n : ℕ} (p : Exponent) (d : PParabolic.CapacityDatum n)
    (z : continuation (ofBall d).domain d.bottom) :
    balayage p (ofBall d).domain d.bottom (compactObstacle (ofBall d)) z =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val := by
  first | exact PParabolic.GeneralReference.balayage_ofBall | (apply PParabolic.GeneralReference.balayage_ofBall; all_goals assumption)

end solution_003

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.exists_eq_ofBall {n : ℕ} (d : CapacityDatum n) (R : ℝ) (hR : 0 < R)
    (hD : d.domain.carrier = euclideanBall R) :
    ∃ d' : PParabolic.CapacityDatum n, d = ofBall d' ∧ d'.radius = R := by
  first | exact PParabolic.GeneralReference.exists_eq_ofBall | (apply PParabolic.GeneralReference.exists_eq_ofBall; all_goals assumption)

end solution_004

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.continuationPotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (v : continuation d.domain d.bottom → ℝ) :
    (∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d) z) ↔
      v = continuationPotential hn p hp d := by
  first | exact PParabolic.GeneralReference.continuationPotential_characterization | (apply PParabolic.GeneralReference.continuationPotential_characterization; all_goals assumption)

end solution_005

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.obstacleMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (ν : Measure (continuation D b)) :
    IsPotentialRieszMeasure p (continuation D b) (balayage p D b ψ) ν ↔
      ν = obstacleMeasure hn p hp D b ψ := by
  first | exact PParabolic.GeneralReference.obstacleMeasure_characterization | (apply PParabolic.GeneralReference.obstacleMeasure_characterization; all_goals assumption)

end solution_006

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.capacitaryMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (ν : Measure (cylinder d.toReferenceCylinder)) :
    IsPotentialRieszMeasure p (cylinder d.toReferenceCylinder)
      (fun z => balayage p d.domain d.bottom (compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩) ν ↔ ν = capacitaryMeasure hn p hp d := by
  first | exact PParabolic.GeneralReference.capacitaryMeasure_characterization | (apply PParabolic.GeneralReference.capacitaryMeasure_characterization; all_goals assumption)

end solution_007

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.continuationPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : continuation (ofBall d).domain d.bottom) :
    (continuationPotential hn p hp (ofBall d) z : EReal) =
      PParabolic.Capacity.reducedContinuation p d ⟨z.val, z.property⟩ := by
  first | exact PParabolic.GeneralReference.continuationPotential_ofBall | (apply PParabolic.GeneralReference.continuationPotential_ofBall; all_goals assumption)

end solution_008

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.capacitaryPotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (v : cylinder d.toReferenceCylinder → ℝ) :
    (∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d)
      ⟨z.val, z.property.1, z.property.2.1⟩) ↔ v = capacitaryPotential hn p hp d := by
  first | exact PParabolic.GeneralReference.capacitaryPotential_characterization | (apply PParabolic.GeneralReference.capacitaryPotential_characterization; all_goals assumption)

end solution_009

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_010

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.continuationMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (ν : Measure (continuation d.domain d.bottom)) :
    IsPotentialRieszMeasure p (continuation d.domain d.bottom)
      (balayage p d.domain d.bottom (compactObstacle d)) ν ↔
      ν = continuationMeasure hn p hp d := by
  first | exact PParabolic.GeneralReference.continuationMeasure_characterization | (apply PParabolic.GeneralReference.continuationMeasure_characterization; all_goals assumption)

end solution_010

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_011

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.capacitaryPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : cylinder (ofBall d).toReferenceCylinder) :
    (capacitaryPotential hn p hp (ofBall d) z : EReal) =
      PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ := by
  first | exact PParabolic.GeneralReference.capacitaryPotential_ofBall | (apply PParabolic.GeneralReference.capacitaryPotential_ofBall; all_goals assumption)

end solution_011

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_012

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.capacitaryMeasure_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    Measure.map (Subtype.val : cylinder (ofBall d).toReferenceCylinder → Space n × ℝ)
      (capacitaryMeasure hn p hp (ofBall d)) =
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → Space n × ℝ)
      (PParabolic.capacitaryMeasure hn p hp d) := by
  first | exact PParabolic.GeneralReference.capacitaryMeasure_ofBall | (apply PParabolic.GeneralReference.capacitaryMeasure_ofBall; all_goals assumption)

end solution_012

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification

namespace PParabolic.GeneralReference

section solution_013

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceIdentification.parabolicCapacity_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    parabolicCapacity hn p hp (ofBall d) = PParabolic.parabolicCapacity hn p hp d := by
  first | exact PParabolic.GeneralReference.parabolicCapacity_ofBall | (apply PParabolic.GeneralReference.parabolicCapacity_ofBall; all_goals assumption)

end solution_013

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceIdentification

end PParabolic.Comparator.ReferenceIdentification
