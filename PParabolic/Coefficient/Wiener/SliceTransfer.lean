/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.CapacityDifferenceWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
import PParabolic.Coefficient.Wiener.Interior
import PParabolic.Coefficient.Wiener.Assembly

/-! The capacity-difference Wiener criterion for equations with measurable coefficients. -/

public section

open Set

namespace PParabolic.Coefficient.Internal

/-- Regularity at the origin is equivalent to divergence of the capacity-difference series
at every positive height, or equivalently at every positive reciprocal natural height. -/
theorem _root_.PParabolic.Coefficient.Internal.coefficient_slice_transfer
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha))) ∧
    (PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
          (1 / (k : ℝ)) (by positivity)))) := by
  have potentialCriterion := potential_assembly hn p hp ν Λ ν₁ A Θ hzero
  have differenceTransfer := forall₂_congr (difference_series_transfer hn p hp ν Λ ν₁ A Θ hzero)
  have allHeights := potentialCriterion.trans differenceTransfer.symm
  exact ⟨allHeights, allHeights.trans
    (reciprocal_capacity_difference_height hn p hp ν Λ ν₁ A Θ hzero).symm⟩


end PParabolic.Coefficient.Internal
