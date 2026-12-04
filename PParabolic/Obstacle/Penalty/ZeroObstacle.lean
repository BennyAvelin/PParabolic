/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
open MeasureTheory
namespace Wiener.Evolution

theorem _root_.PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (N : ℝ) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (∀ t, u t = 0) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
        (fun (_ : PParabolic.Space n) (_ : PParabolic.FunctionSpaces.Evolution.Time b T) s => N * max (0 - max s 0) 0) u := by
  refine ⟨0, fun _ => rfl, rfl, (fun _ => 0), (fun _ => 0), ?_⟩
  refine ⟨memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => by simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  · intro v φ _ _ _
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  · exact Filter.Eventually.of_forall fun t v => by
      simp only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero]
      have hz := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      have hi : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((0 : PParabolic.FunctionSpaces.GradientLp p D) x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
        calc
          _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_congr_ae
            (hz.mono fun x hx => by rw [hx]; simp [PParabolic.Equation.pFlux])
          _ = 0 := integral_zero _ _
      have hr (s : ℝ) : max (0 - max s 0) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_max_right s 0))
      simpa only [hr, mul_zero, zero_mul, integral_zero, zero_apply,
        zero_add] using hi

end Wiener.Evolution

