/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Congr
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Compact interior domains and an auxiliary plateau for local entropy testing. -/

public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall (n : ℕ) (r : ℝ) :
    IsCompact (closure (PParabolic.euclideanBall (n := n) r)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (PParabolic.Analysis.isBounded_euclideanBall r).closure

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset {n : ℕ} {r R : ℝ} (h : r < R) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hs : closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => show PParabolic.spatialLength x ≤ r from le_of_lt hx)
      (isClosed_Iic.preimage hc)
  intro x hx
  exact lt_of_le_of_lt (hs hx) h

/-- An actual compact auxiliary multiplier equal to one near the entropy
cutoff. Its support is already inside a fixed strictly interior domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_auxiliary_cutoff {n : ℕ} {η : PParabolic.Space n → ℝ}
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ PParabolic.euclideanBall (7 / 8)) :
    ∃ ξ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ PParabolic.euclideanBall (15 / 16) ∧
      tsupport ξ ⊆ PParabolic.euclideanBall (31 / 32) ∧
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport η), ξ x = 1) := by
  have hs : tsupport η ⊆ PParabolic.euclideanBall (15 / 16) := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < (7 / 8 : ℝ) from hsη hx) (by norm_num)
  obtain ⟨ξ, hξ, hcξ, hsξ, hξ01, hξ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcη.isCompact (PParabolic.Analysis.isOpen_euclideanBall (15 / 16)) hs
  refine ⟨ξ, hξ, hcξ, hsξ, ?_, hξ01, hξ1⟩
  intro x hx
  exact lt_trans (show PParabolic.spatialLength x < (15 / 16 : ℝ) from hsξ hx) (by norm_num)

/-- The auxiliary physical gradient vanishes on the entire entropy support,
including its boundary, because the plateau holds on a neighborhood. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.gradient_eq_zero_of_plateau {n : ℕ} {ξ : PParabolic.Space n → ℝ}
    {K : Set (PParabolic.Space n)} (hξ : ∀ᶠ y in 𝓝ˢ K, ξ y = 1)
    {x : PParabolic.Space n} (hx : x ∈ K) : PParabolic.FunctionSpaces.smoothSpatialGradient ξ x = 0 := by
  have heq : ξ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hξ.filter_mono (nhds_le_nhdsSet hx)
  have hderiv : fderiv ℝ ξ x = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 1
  apply PiLp.ext
  intro i
  change fderiv ℝ ξ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hderiv, zero_apply]

end Wiener.LocalEnergy.Entropy.Estimate
