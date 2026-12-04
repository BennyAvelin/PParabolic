/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
namespace Wiener
end Wiener


/-!
# Slow reparameterization of an existing approximation sequence

An arbitrary real weight sequence can be sampled slowly enough that its product
with a prescribed null sequence tends to zero. The approximation corollary
preserves a supplied limit; it does not construct a dense approximation.
-/

public section

open Filter Topology

namespace Wiener

/-- Sample any real weight sequence along indices tending to infinity slowly
 enough that multiplication by a given real null sequence still tends to zero. -/
private theorem exists_tendsto_atTop_mul_tendsto_zero
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (A : ℕ → ℝ) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      Tendsto (fun j => h j * A (κ j)) atTop (𝓝 0) := by
  classical
  have hN (m : ℕ) : ∃ N : ℕ, ∀ j ≥ N, |h j * A m| ≤ 1 / ((m : ℝ) + 1) := by
    have hlim : Tendsto (fun j => |h j * A m|) atTop (𝓝 0) := by
      simpa only [zero_mul, abs_zero] using (hh.mul_const (A m)).abs
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 _ hpos)
    exact ⟨N, fun j hj => (hN j hj).le⟩
  choose N hN using hN
  let S (j : ℕ) := (Finset.range (j + 1)).filter (fun m => N m ≤ j)
  let κ (j : ℕ) := (S j).sup id
  have hmem (m j : ℕ) (hm : m ≤ j) (hNj : N m ≤ j) : m ∈ S j := by
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm), hNj⟩
  have hκ : Tendsto κ atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (max m (N m))] with j hj
    exact Finset.le_sup (f := id) (hmem m j (le_trans (le_max_left _ _) hj)
      (le_trans (le_max_right _ _) hj))
  refine ⟨κ, hκ, ?_⟩
  have hbound : ∀ᶠ j in atTop, |h j * A (κ j)| ≤ 1 / ((κ j : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (N 0)] with j hj
    obtain ⟨m, hm, heq⟩ := (S j).exists_mem_eq_sup ⟨0, hmem 0 j (Nat.zero_le j) hj⟩ id
    have hκmem : κ j ∈ S j := by
      change (S j).sup id ∈ S j
      rw [heq]
      exact hm
    exact hN (κ j) j (Finset.mem_filter.1 hκmem).2
  apply squeeze_zero_norm' _ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ)
  simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound

/-- Reindex a supplied approximation without changing its image limit, while
 making any fixed real power of its norm negligible after multiplication by a
 prescribed null sequence. No density assertion is included. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_slow_reindexed_approximation
    {X Y : Type*} [NormedAddCommGroup X] [TopologicalSpace Y]
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (v : ℕ → X) (J : X → Y) {q : Y}
    (hv : Tendsto (fun m => J (v m)) atTop (𝓝 q)) (r : ℝ) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      ∃ w : ℕ → X, (∀ j, w j = v (κ j)) ∧
        Tendsto (fun j => J (w j)) atTop (𝓝 q) ∧
        Tendsto (fun j => h j * ‖w j‖ ^ r) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hmul⟩ := Wiener.exists_tendsto_atTop_mul_tendsto_zero hh (fun m => ‖v m‖ ^ r)
  exact ⟨κ, hκ, (fun j => v (κ j)), (fun _ => rfl), hv.comp hκ, hmul⟩

end Wiener
