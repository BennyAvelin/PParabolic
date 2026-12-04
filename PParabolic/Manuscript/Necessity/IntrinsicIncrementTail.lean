/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicTest
public section
noncomputable section
namespace Wiener.Necessity
open Filter
open scoped Topology

/-- A convergent singular Wiener series admits strictly larger positive
increments whose tail has an arbitrarily small prescribed budget. -/
theorem exists_singular_increments_above_omega_small_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j)) :
    ∃ (N : ℕ) (d : ℕ → ℝ), 1 ≤ N ∧
      Summable (fun k : ℕ => d (k + N)) ∧
      (∀ i, N ≤ i → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p
        (Or.inl ⟨hpc, hp2⟩) T a ha i < d i) ∧
      (∑' k : ℕ, d (k + N)) ≤ ε * a := by
  let ω : ℕ → ℝ := fun j =>
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j
  let d : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hd : Summable d := hω.add hgeom
  have hδ : 0 < ε * a := mul_pos hε ha
  have hpartial : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, d j) atTop
      (𝓝 (∑' j : ℕ, d j)) := hd.hasSum.tendsto_sum_nat
  let S : ℝ := ∑' j : ℕ, d j
  have htaildiff : Tendsto (fun k : ℕ => S - ∑ j ∈ Finset.range k, d j)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => S) atTop (𝓝 S)).sub hpartial
    simpa [S] using h
  have heventually : ∀ᶠ k : ℕ in atTop,
      |S - ∑ j ∈ Finset.range k, d j| < ε * a := by
    filter_upwards [htaildiff.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 heventually
  let N := max N₀ 1
  have hsmall : (∑' j : ℕ, d (j + N)) < ε * a := by
    have hclose := hN₀ N (le_max_left N₀ 1)
    have hsum := hd.sum_add_tsum_nat_add N
    have hEq : (∑' j : ℕ, d (j + N)) = S - ∑ j ∈ Finset.range N, d j := by
      dsimp [S]
      linarith
    rw [hEq]
    exact (abs_lt.mp hclose).2
  refine ⟨N, d, le_max_right N₀ 1, (summable_nat_add_iff N).2 hd, ?_, hsmall.le⟩
  intro i _hi
  exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i)

end Wiener.Necessity
