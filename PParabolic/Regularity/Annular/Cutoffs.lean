/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Geometry
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Annular
end Wiener.LocalEnergy.Annular


/-! Fixed smooth spatial and temporal cutoffs for sufficiency Step 3. -/

public section
noncomputable section
open Set
open scoped ContDiff

namespace Wiener.LocalEnergy.Annular

/-- The fixed annular cutoffs, chosen before any solution data. The spatial bound
is for the actual physical Euclidean gradient. Both plateaus include their endpoints. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_cutoffs (n : ℕ) :
    ∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Kx Kt : ℝ),
      0 ≤ Kx ∧ 0 ≤ Kt ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus n, χ x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ Kx) ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime, θ t = 1) ∧
      (∀ t, |deriv θ t| ≤ Kt) := by
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedInnerAnnulus n)
      (PParabolic.Regularity.Internal.LocalEnergy.Annular.isOpen_outerAnnulus n) (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus_subset_outerAnnulus n)
  obtain ⟨θ, hθ, hcθ, hsθ, hθ01, hθ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (K := PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime) (U := PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime)
      isCompact_Icc isOpen_Ioo PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime_subset_outerTime
  have hg : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient χ) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by norm_num))
  have hcg : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient χ) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcχ
  obtain ⟨Kx, hKx⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  have hdt : Continuous (deriv θ) := hθ.continuous_deriv (by norm_num)
  obtain ⟨Kt, hKt⟩ := hdt.norm.bddAbove_range_of_hasCompactSupport hcθ.deriv.norm
  refine ⟨χ, θ, Kx, Kt, ?_, ?_, hχ, hcχ, hsχ, hχ01,
    hχ1.self_of_nhdsSet, ?_, hθ, hcθ, hsθ, hθ01, hθ1.self_of_nhdsSet, ?_⟩
  · exact (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient χ 0)).trans (hKx (mem_range_self 0))
  · exact (norm_nonneg (deriv θ 0)).trans (hKt (mem_range_self 0))
  · intro x
    exact hKx (mem_range_self x)
  · intro t
    simpa only [Real.norm_eq_abs] using hKt (mem_range_self t)

end Wiener.LocalEnergy.Annular
