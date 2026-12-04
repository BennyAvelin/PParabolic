/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
public import PParabolic.Boundary.Sufficiency.IntrinsicTest
public import PParabolic.Boundary.Sufficiency.SelectedCylinderContainment
public import PParabolic.Boundary.Selection.FiniteSelection
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Sufficiency.FiniteAccumulation
public import PParabolic.Boundary.Sufficiency.FiniteUnionSaturationPerronBound
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Perron.Perron
import PParabolic.Boundary.Regular.PastRegularity
public import PParabolic.Boundary.Sufficiency.DivergencePerronOrderUse
import PParabolic.Boundary.Sufficiency.BoundaryPreparation
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Filter Wiener Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory
open scoped BigOperators Topology
/-- The negative-time geometric slices see the same complement in both domains. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.intrinsic_small_defect_past_slice_source {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (j : ℕ) (r : ℝ) :
    Θᶜ ∩ (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) =
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)ᶜ ∩
        (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) := by
  have ht : 0 < PParabolic.intrinsicTime j := by dsimp [PParabolic.intrinsicTime]; positivity
  ext z
  change (z ∉ Θ ∧ z.1 ∈ closure (PParabolic.euclideanBall r) ∧ z.2 ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) ↔
    (z ∉ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ∧ z.1 ∈ closure (PParabolic.euclideanBall r) ∧ z.2 ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  constructor
  · rintro ⟨hz,hx,htime⟩
    exact ⟨fun h => hz h.1,hx,htime⟩
  · rintro ⟨hz,hx,htime⟩
    refine ⟨?_,hx,htime⟩
    intro hΘ
    apply hz
    exact ⟨hΘ, by change z.2 < 0; linarith [htime.2]⟩

end Wiener.Sufficiency
