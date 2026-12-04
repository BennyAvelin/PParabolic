/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Filter Wiener
open scoped Topology
namespace Wiener.Comparison

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.barrierFamily_boundary_separation {n : ℕ} {p : PParabolic.Exponent}
    {Θ : Set (PParabolic.Space n × ℝ)} {ξ0 : PParabolic.Space n × ℝ}
    {w : ℕ → PParabolic.Space n × ℝ → EReal} (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w) :
    ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ ξ ∈ frontier Θ,
      1 / (k : ℝ) ≤ Real.sqrt (PParabolic.spatialLength (ξ.1 - ξ0.1) ^ 2 + (ξ.2 - ξ0.2) ^ 2) →
      (k : EReal) ≤ Filter.liminf (w j) (𝓝[Θ] ξ) := by
  exact hw.2

private theorem barrierFamily_zero {n : ℕ} {p : PParabolic.Exponent}
    {Θ : Set (PParabolic.Space n × ℝ)} {ξ0 : PParabolic.Space n × ℝ}
    {w : ℕ → PParabolic.Space n × ℝ → EReal} (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w) :
    ∀ j : ℕ, Tendsto (w j) (𝓝[Θ] ξ0) (𝓝 0) := by
  intro j
  exact (hw.1 j).2.2

private theorem strongBarrierFamily_growth {n : ℕ} {p : PParabolic.Exponent}
    {Θ : Set (PParabolic.Space n × ℝ)} {ξ0 : PParabolic.Space n × ℝ}
    {w : ℕ → PParabolic.Space n × ℝ → EReal} (hw : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p Θ ξ0 w) :
    (∀ j, ContinuousOn (w j) Θ) ∧
    ∃ d : PParabolic.Space n × ℝ → ℝ, ContinuousOn d (closure Θ) ∧
      (∀ z ∈ closure Θ, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ0)) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ z ∈ Θ, ((k : ℝ) * d z : EReal) ≤ w j z := by
  exact ⟨hw.2.1, hw.2.2⟩

end Wiener.Comparison
