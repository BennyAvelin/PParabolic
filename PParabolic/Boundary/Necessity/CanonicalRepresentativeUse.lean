/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Filter
open scoped Topology
namespace Wiener.Necessity

/-- Assuming `hsuper` is superparabolic and `hbounded` bounds `u` on open `U`,
the past canonical lower representative agrees with `u` at each `z ∈ U`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_canonical_use_site
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hsuper : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hbounded : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩ := by
  have hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ M := by
    intro z hz
    obtain ⟨M,hM⟩ := hbounded
    refine ⟨Set.univ, univ_mem, M, ?_⟩
    intro y hy
    exact hM y hy.2
  exact (PParabolic.Perron.Internal.Legacy.Capacity.bounded_superparabolic_pointwise_canonical_source hn p hp U hU u
    hsuper hloc z hz).1

end Wiener.Necessity
end
