/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Wiener.Necessity

/-- Strict smallness survives the actual positive mass regularization.
The strict margin is retained rather than inferred from a non-strict bound. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.eventually_shifted_mass_small (S V L c R r lambda : ℝ)
    (hr : 0 < r) (hsmall : L*S^r < c*R^lambda) :
    ∀ᶠ eps in 𝓝 (0 : ℝ), L*(S+eps*V)^r < c*R^lambda := by
  have hc : Continuous (fun eps : ℝ => L*(S+eps*V)^r) :=
    continuous_const.mul ((Real.continuous_rpow_const hr.le).comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  have ht : Tendsto (fun eps : ℝ => L*(S+eps*V)^r) (𝓝 0) (𝓝 (L*S^r)) := by
    simpa only [zero_mul,add_zero] using hc.continuousAt.tendsto (x := 0)
  exact ht.eventually (eventually_lt_nhds hsmall)

/-- A bound established for every sufficiently small positive regularization
passes to its literal unregularized scalar RHS, including zero source mass. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.le_of_eventually_shifted_mass_bound (F B S V r : ℝ) (hr : 0 < r)
    (H : ∀ᶠ eps in 𝓝[>] (0 : ℝ), F ≤ B*(S+eps*V)^r) :
    F ≤ B*S^r := by
  have hc : Continuous (fun eps : ℝ => B*(S+eps*V)^r) :=
    continuous_const.mul ((Real.continuous_rpow_const hr.le).comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  have ht : Tendsto (fun eps : ℝ => B*(S+eps*V)^r) (𝓝[>] 0) (𝓝 (B*S^r)) := by
    simpa only [zero_mul,add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht H
end Wiener.Necessity
