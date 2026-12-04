/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! A fixed compact physical-space cutoff for the unit-scale entropy mass estimate. -/

public section
noncomputable section
open Set
open scoped ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- The cutoff and its physical Euclidean gradient bound are chosen before any
solution data. Its support is already inside the strictly smaller ball B_(7/8),
so local energy data suffice for every subsequent test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_unit_mass_cutoff (n : ℕ) :
    ∃ (η : PParabolic.Space n → ℝ) (K : ℝ),
      0 ≤ K ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ PParabolic.euclideanBall (7 / 8) ∧
      tsupport η ⊆ PParabolic.euclideanBall 1 ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (3 / 4), η x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K) := by
  have hlen : Continuous (PParabolic.spatialLength (n := n)) := by
    change Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcompact : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (3 / 4 : ℝ)} := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hlen)
    apply (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).subset
    intro x hx
    change PParabolic.spatialLength x < 1
    exact lt_of_le_of_lt hx (by norm_num)
  have hsub : {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (3 / 4 : ℝ)} ⊆
      PParabolic.euclideanBall (7 / 8) := by
    intro x hx
    change PParabolic.spatialLength x ≤ (3 / 4 : ℝ) at hx
    exact lt_of_le_of_lt hx (by norm_num)
  obtain ⟨η, hη, hcη, hsη, hη01, hη1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcompact (PParabolic.Analysis.isOpen_euclideanBall (7 / 8)) hsub
  obtain ⟨K, hK⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hη.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη).norm
  refine ⟨η, K, (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient η 0)).trans
    (hK (mem_range_self 0)), hη, hcη, hsη, ?_, hη01, ?_, ?_⟩
  · intro x hx
    change PParabolic.spatialLength x < 1
    exact lt_trans (show PParabolic.spatialLength x < (7 / 8 : ℝ) from hsη hx) (by norm_num)
  · intro x hx
    exact hη1.self_of_nhdsSet x (show PParabolic.spatialLength x ≤ (3 / 4 : ℝ) from le_of_lt hx)
  · intro x
    exact hK (mem_range_self x)

end Wiener.LocalEnergy.Entropy.Estimate
