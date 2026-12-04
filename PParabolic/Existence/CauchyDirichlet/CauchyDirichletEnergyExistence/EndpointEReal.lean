/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Extended-real terminal lower semicontinuity. -/
@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Terminal weak convergence yields the extended-real squared-norm liminf. -/
private theorem dd12_weak_norm_sq_ereal_liminf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (y : E)
    (h : ∀ w, Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w))) :
    ((‖y‖ ^ 2 : ℝ) : EReal) ≤ liminf (fun j => ((‖x j‖ ^ 2 : ℝ) : EReal)) atTop := by
  apply (Filter.le_liminf_iff).2
  intro z hz
  obtain ⟨r, hzr, hr⟩ := EReal.exists_between_coe_real hz
  have hr' : r < ‖y‖ ^ 2 := EReal.coe_lt_coe_iff.mp hr
  let ε : ℝ := (‖y‖ ^ 2 - r) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he := (h y).eventually
    (lt_mem_nhds (show inner ℝ y y - ε / 2 < inner ℝ y y by linarith))
  filter_upwards [he] with j hj
  rw [real_inner_self_eq_norm_sq] at hj
  have hn := sq_nonneg ‖x j - y‖
  rw [norm_sub_sq_real] at hn
  have hreal : r < ‖x j‖ ^ 2 := by dsimp [ε] at *; nlinarith
  exact hzr.trans (EReal.coe_lt_coe_iff.mpr hreal)
/-- Continuous-dual weak convergence implies the extended-real terminal bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_dual_norm_sq_ereal_liminf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (y : E)
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun j => L (x j)) atTop (𝓝 (L y))) :
    ((‖y‖ ^ 2 : ℝ) : EReal) ≤ liminf (fun j => ((‖x j‖ ^ 2 : ℝ) : EReal)) atTop := by
  apply Wiener.Resolutivity.Dirichlet.dd12_weak_norm_sq_ereal_liminf x y
  intro w
  exact h ((innerSL ℝ).flip w)
end Wiener.Resolutivity.Dirichlet
end
