/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Existence
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
open MeasureTheory
namespace Wiener.Evolution

-- BEGIN DECLARATION exists_unique_clipped_penalty
theorem _root_.PParabolic.Obstacle.Internal.Evolution.exists_unique_clipped_penalty
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (N a : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hmeas : NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a) :
    let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T (N*a)
      (fun x t s => N * max (ψ x t - max s 0) 0) ∧
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      0 ≤ N * max (ψ y.1 y.2 - max s 0) 0 ∧
      N * max (ψ y.1 y.2 - max s 0) 0 ≤ N*a ∧
      (N * max (ψ y.1 y.2 - max s 0) 0)*s ≤ N*a^2) ∧
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
        (fun x t s => N * max (ψ x t - max s 0) 0) u ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
          (fun x t s => N * max (ψ x t - max s 0) 0) v → v = u) := by
  dsimp only
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T (N*a)
      (fun x t s => N * max (ψ x t - max s 0) 0) := by
    constructor
    · constructor
      · intro s
        exact (aemeasurable_const.mul ((hmeas.aemeasurable.sub aemeasurable_const).max aemeasurable_const)).nullMeasurable
      · exact Filter.Eventually.of_forall (fun y => continuous_const.mul
          ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
    · filter_upwards [hψ] with y hy
      constructor
      · intro s
        rw [abs_of_nonneg (mul_nonneg hN (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_left
          (max_le ((sub_le_self _ (le_max_right s 0)).trans hy.2) ha) hN
      · intro s t hst
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) hN
  refine ⟨hg, ?_, ?_⟩
  · filter_upwards [hψ] with y hy
    intro s
    have hk0 : 0 ≤ max (ψ y.1 y.2 - max s 0) 0 := le_max_right _ _
    have hka : max (ψ y.1 y.2 - max s 0) 0 ≤ a :=
      max_le ((sub_le_self _ (le_max_right s 0)).trans hy.2) ha
    refine ⟨mul_nonneg hN hk0, mul_le_mul_of_nonneg_left hka hN, ?_⟩
    by_cases hs : s ≤ a
    · have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hN hk0)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka hN) ha
      nlinarith only [h1, h2]
    · have hz : max (ψ y.1 y.2 - max s 0) 0 = 0 :=
        max_eq_right (by linarith only [hy.2, le_max_left s 0, lt_of_not_ge hs])
      rw [hz, mul_zero, zero_mul]
      exact mul_nonneg hN (sq_nonneg a)
  · obtain ⟨u, hu, _, huniq⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
      n hn p _ D ho hb hboundary b T hbt (N*a) _ hg 0
    exact ⟨u, hu, huniq⟩
-- END DECLARATION exists_unique_clipped_penalty

end Wiener.Evolution
