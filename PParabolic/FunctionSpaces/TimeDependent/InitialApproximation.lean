/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Initial Euler approximations from actual Dirichlet density and slow selection. -/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.TimeDependent.SlowApproximation
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Wiener.DirichletSpace

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- Arbitrary H data have actual V approximants with the required weighted
initial-energy decay and a uniform H bound. Neither approximation is an input. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.DirichletSpace.exists_initial_euler_approximation (q : PParabolic.FunctionSpaces.ValueLp D) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) :
    ∃ w : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j)) hp)) atTop (𝓝 q) ∧
      Tendsto (fun j => h j * ‖w j‖ ^ p.val) atTop (𝓝 0) ∧
      ∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j)) hp)‖ ≤ ‖q‖ + 1 := by
  obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_seq_tendsto_toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp q
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hv) 1 zero_lt_one
  let v₀ (j : ℕ) := v (N + j)
  have ht : Tendsto (fun j : ℕ => N + j) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with j hj
    exact le_trans hj (Nat.le_add_left j N)
  have hv₀ : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (v₀ j)) atTop (𝓝 q) :=
    hv.comp ht
  have hbound (j : ℕ) : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q‖ + 1 := by
    have hc := (hN (N + j) (Nat.le_add_right N j)).le
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply, dist_eq_norm] at hc
    change ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp) - q‖ ≤ 1 at hc
    have hs := norm_add_le ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp) - q) q
    rw [sub_add_cancel] at hs
    linarith only [hc, hs]
  obtain ⟨κ, _, w, hw, hlim, hrate⟩ := PParabolic.FunctionSpaces.Internal.exists_slow_reindexed_approximation hh v₀
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp) hv₀ p.val
  refine ⟨w, hlim, hrate, ?_⟩
  intro j
  rw [hw j]
  exact hbound (κ j)

/-- In particular, the source uniform steps S/(j+1) admit initial approximants
with vanishing weighted V energy and the same global H bound. -/
private theorem exists_initial_uniform_euler_approximation (q : PParabolic.FunctionSpaces.ValueLp D) (S : ℝ) :
    ∃ w : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j)) hp)) atTop (𝓝 q) ∧
      Tendsto (fun j : ℕ => (S / ((j : ℝ) + 1)) * ‖w j‖ ^ p.val) atTop (𝓝 0) ∧
      ∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j)) hp)‖ ≤ ‖q‖ + 1 := by
  apply PParabolic.FunctionSpaces.Internal.DirichletSpace.exists_initial_euler_approximation hn ho hb p hp q
  simpa only [mul_zero, mul_one_div] using
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

end Wiener.DirichletSpace
end
