/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Moser.Cutoff.Spatial
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set
namespace Wiener.Necessity

/-- The genuine source ball cutoff has a uniform C/R physical gradient bound.
The cutoff and all its smoothness/support/range properties are constructed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R : ℝ), 0 < R →
      ∃ chi : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
        tsupport chi ⊆ PParabolic.euclideanBall (3*R) ∧ (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*R), chi x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ C/R) := by
  obtain ⟨K,hK0,hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨8*K+1,by linarith,?_⟩
  intro n R hR
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (2*R) (3*R),
    PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n _ _,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff (by linarith) (by linarith),
    PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset (by linarith) (by linarith),
    PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds _ _,?_,?_⟩
  · intro x hx
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one (by linarith) (by linarith) (le_of_lt hx)
  · intro x
    have H := PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK0 hK
      (show 0 ≤ 2*R by linarith) (show 2*R < 3*R by linarith) x
    rw [show 3*R-2*R = R by ring] at H
    exact H.trans (div_le_div_of_nonneg_right (by linarith) hR.le)
end Wiener.Necessity
