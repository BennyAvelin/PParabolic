/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
namespace Wiener.Necessity
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.innerCore {n : ℕ} (E : Set (PParabolic.Space n × ℝ)) (ρ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  E ∩ {z | PParabolic.spatialLength z.1 ≤ ρ}
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.outerRemainder {n : ℕ} (E : Set (PParabolic.Space n × ℝ)) (ρ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  E ∩ {z | ρ ≤ PParabolic.spatialLength z.1}
theorem _root_.PParabolic.Capacity.Internal.Necessity.core_remainder_decomposition {n : ℕ} (E : Set (PParabolic.Space n × ℝ)) (ρ : ℝ) :
    PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∪ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = E ∧
    PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∩ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = E ∩ {z | PParabolic.spatialLength z.1 = ρ} := by
  constructor
  · ext z
    change (z ∈ E ∧ PParabolic.spatialLength z.1 ≤ ρ) ∨ (z ∈ E ∧ ρ ≤ PParabolic.spatialLength z.1) ↔ z ∈ E
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      rcases le_total (PParabolic.spatialLength z.1) ρ with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
  · ext z
    change ((z ∈ E ∧ PParabolic.spatialLength z.1 ≤ ρ) ∧ (z ∈ E ∧ ρ ≤ PParabolic.spatialLength z.1)) ↔
      (z ∈ E ∧ PParabolic.spatialLength z.1 = ρ)
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1,h.2.le⟩,⟨h.1,h.2.ge⟩⟩⟩
end Wiener.Necessity
