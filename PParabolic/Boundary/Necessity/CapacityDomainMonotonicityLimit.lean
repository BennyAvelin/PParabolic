/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.CompactCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The capacity of decreasing compact neighborhoods converges in the same
finite reference cylinder, in both the extended and real mass carriers. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.compactCapacity_decreasing_neighborhood_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (Kj : ℕ → Set (PParabolic.Space n × ℝ))
    (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d)
    (hdec : Antitone Kj) (hK : (⋂ j, Kj j) = d.compactSet) :
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
    Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d)) ∧
    Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)).toReal) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) := by
  have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_decreasing_mass_limit_source hn p hp d Kj hKj hKjQ hdec hK
  exact ⟨h.2.2.1, h.2.2.2⟩

end Wiener.Necessity
