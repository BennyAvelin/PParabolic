/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Comparison.Nested
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Nested-ball comparisons for homogeneous PDE solutions, including equal initial
data and the radii used in the singular positivity estimate. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- Assuming bounded nonnegative initial data (`hv0`, `hu0`), homogeneous
energy solutions (`hv`, `hu`), and equal restricted initial data (`hi`), the
inner solution lies below the outer solution on every closed-time slice. -/
private theorem nested_ball_comparison_of_initial_eq
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (r s : ℝ) (hr : 0 < r) (hrs : r < s) (T : ℝ) (hT : 0 < T)
    (a A : ℝ) (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall r)) (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall s))
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall r) 0 T) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall s) 0 T)
    (hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v0 x ∧ v0 x ≤ a)
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall s), 0 ≤ u0 x ∧ u0 x ≤ A)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r)
      hp hT v0 (fun _ _ _ => 0) v)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall s) (PParabolic.Analysis.isBounded_euclideanBall s)
      hp hT u0 (fun _ _ _ => 0) u)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), v0 x = u0 x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), v t x ≤ u t x :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.nested_ball_comparison n hn p hp r s hr hrs T hT a A v0 u0 v u hv0 hu0 hv hu (hi.mono fun _ hx => hx.le)

/-- Assuming the bounded initial data (`hv0`, `hu0`), the homogeneous energy
solutions (`hv`, `hu`), and initial order (`hi`), the solution on the ball of
radius `6 * R` lies below the one on the ball of radius `12 * R` at every
closed time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.six_twelve_ball_comparison
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (T : ℝ) (hT : 0 < T)
    (a A : ℝ) (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R)))
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (12 * R)))
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (12 * R)) 0 T)
    (hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), 0 ≤ v0 x ∧ v0 x ≤ a)
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (12 * R)), 0 ≤ u0 x ∧ u0 x ≤ A)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
      (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) hp hT v0 (fun _ _ _ => 0) v)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (12 * R))
      (PParabolic.Analysis.isBounded_euclideanBall (12 * R)) hp hT u0 (fun _ _ _ => 0) u)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), v0 x ≤ u0 x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), v t x ≤ u t x := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.nested_ball_comparison n hn p hp (6 * R) (12 * R)
    (mul_pos (by norm_num) hR) (by linarith only [hR]) T hT
    a A v0 u0 v u hv0 hu0 hv hu hi

/-- Assuming bounded nonnegative initial data (`hv0`, `hu0`), homogeneous energy
solutions (`hv`, `hu`), and initial order (`hi`) on the radius-12 ball, its
solution lies below the radius-64 solution at every closed time. -/
private theorem twelve_sixtyFour_ball_comparison
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (T : ℝ) (hT : 0 < T) (a A : ℝ)
    (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 12))
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 12) 0 T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T)
    (hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 12), 0 ≤ v0 x ∧ v0 x ≤ a)
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u0 x ∧ u0 x ≤ A)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 12)
      (PParabolic.Analysis.isBounded_euclideanBall 12) hp hT v0 (fun _ _ _ => 0) v)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp hT u0 (fun _ _ _ => 0) u)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 12), v0 x ≤ u0 x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 12), v t x ≤ u t x :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.nested_ball_comparison n hn p hp 12 64 (by norm_num) (by norm_num)
    T hT a A v0 u0 v u hv0 hu0 hv hu hi

end Wiener.LocalEnergy.Singular
