/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.CapacityDifferenceWienerTerm

/-! The three coefficient Wiener term formulas. -/

public section

set_option autoImplicit false

open Set MeasureTheory

namespace PParabolic.Coefficient

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)
open PParabolic.Coefficient.Internal
  (intrinsicCapacityData receivingRadius receivingSliceData receivingUnionData)

variable {n : ℕ}

/-- The compact potential at the origin divided by the prescribed height. -/
theorem potentialTermFormula (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ hΘ a ha j.val)
    potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ a ha j =
      compactPotential hn p hp ν Λ ν₁ A d
        (d.toReferenceCylinder.rayInclusion ⟨0, potential_origin_mem p Θ hΘ a ha j.val⟩) / a :=
  rfl

/-- The supremum of zero and the increments passing the intrinsic capacity test. -/
theorem intrinsicTermFormula (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j =
      sSup ({q : ℝ | ∃ (hq : 0 < q) (hqa : q ≤ a),
        Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
          Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
            (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ L hL a ha j q hq hqa))} ∪ {0}) :=
  rfl

/-- The normalized capacity difference for the obstacle, receiving slice, and their union. -/
theorem _root_.PParabolic.Coefficient.difference_term {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ hΘ a ha j =
      (parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall (potentialTestData p Θ hΘ a ha j.val)) +
        parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall (receivingSliceData p Θ hΘ a ha j)) -
        parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall (receivingUnionData p Θ hΘ a ha j))) /
        (a * (volume (euclideanBall (n := n) (receivingRadius p j))).toReal) :=
  rfl

end PParabolic.Coefficient
