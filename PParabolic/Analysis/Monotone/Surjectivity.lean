/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Monotone.StationaryDense
public import PParabolic.Analysis.Monotone.StationaryProjectionZero
public import PParabolic.Analysis.Monotone.StationaryMinty
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The equation for a general monotone stationary operator follows by combining
the dense-span, Galerkin-zero, and stationary Minty limit theorems. -/

@[expose] public section

namespace Wiener.Resolutivity.Obstacle

/-- The continuous Browder--Minty surjectivity statement used by the
resolutivity obstacle construction. Reflexivity is expressed by surjectivity
of the canonical bidual evaluation map. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (hVreflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (B : V → StrongDual ℝ V)
    (hmono : ∀ x y : V, 0 ≤ (B x - B y) (x - y))
    (hB : Continuous B)
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ,
      ∀ v : V, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hCoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (B v) v / ‖v‖) :
    ∀ f : StrongDual ℝ V, ∃ u : V, B u = f := by
  intro f
  obtain ⟨_, _, _, u, _, _, htail⟩ :=
    PParabolic.Analysis.Internal.Resolutivity.Obstacle.stationary_minty_step B f hB hBbounded hmono hCoercive hVreflexive
  rcases htail with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBu⟩
  exact ⟨u, hBu⟩

end Wiener.Resolutivity.Obstacle

end
