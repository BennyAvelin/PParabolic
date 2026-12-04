/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- The order-bounded reaction sequence has a weak-star convergent
subsequence on the original finite source cylinder. -/
private theorem cData_c11_reaction_weakStar_of_order
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (N : ℕ)
    (hfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hOrder : ∀ k : ℕ,
      0 ≤ mu (N + k) ∧ mu (N + k) ≤ Lp.posPart R) :
    ∃ muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ τ : ℕ → ℕ,
      StrictMono τ ∧ 0 ≤ muLimit ∧ muLimit ≤ Lp.posPart R ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (N + τ k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let H := Lp.posPart R
  let _ : IsFiniteMeasure μ := hfinite
  let _ : IsSeparable μ := inferInstance
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_weakStar_subsequence_of_order_interval H
    (fun k => mu (N + k)) (fun k => hOrder k)

end Wiener.Resolutivity.Obstacle
end
