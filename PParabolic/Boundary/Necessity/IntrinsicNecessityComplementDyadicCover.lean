/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingGroupedSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener

/-- The source's dyadic complementary bands cover the stated local past. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover {n : ℕ}
    (Theta : Set (PParabolic.Space n × ℝ)) (R0 : ℝ) (N : ℕ)
    (z : PParabolic.Space n × ℝ) (hz : z ∉ Theta)
    (hx : PParabolic.spatialLength z.1 ≤ R0)
    (ht : -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2) (ht0 : z.2 < 0) :
    ∃ j : ℕ, N ≤ j ∧ z ∈ Thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))) := by
  obtain ⟨k, hk1, hk2⟩ := PParabolic.Boundary.Internal.Necessity.dyadic_negative_time_cover z.2 ht0
  have hn : (N : ℤ) ≤ k + 1 := by
    by_contra h
    have hlt : k + 1 < (N : ℤ) := by omega
    have hm := PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono hlt
    change -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 at ht
    change z.2 ≤ PParabolic.Boundary.Necessity.iterationTime (k+1) at hk2
    change PParabolic.Boundary.Necessity.iterationTime (N : ℤ) < z.2 at ht
    linarith
  have hj : 0 ≤ k + 1 := le_trans (Int.natCast_nonneg N) hn
  let j : ℕ := (k+1).toNat
  have hjc : (j : ℤ) = k+1 := Int.toNat_of_nonneg hj
  have hnj : N ≤ j := by exact_mod_cast (hjc ▸ hn)
  refine ⟨j, hnj, hz, hx, ?_, ?_⟩
  · have hprev := (PParabolic.Boundary.Internal.Necessity.iteration_time_identities (j : ℤ)).1
    rw [hjc] at hprev
    have he : k + 1 - 1 = k := by omega
    rw [he] at hprev
    rw [hjc]
    linarith
  · rw [hjc]
    exact hk2

end Wiener.Necessity
end
