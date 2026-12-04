/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.Existence
import PParabolic.Regularity.Singular.Comparison.Nested
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Auxiliary zero-boundary solutions on smaller balls are ordered below the
original homogeneous energy solution. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Singular.Lower

/-- Assuming bounded nonnegative initial data (`hbound`) and the original
homogeneous energy solution (`hu`), there is an auxiliary solution on every
smaller ball with the same restricted initial data and an order bound by the
original solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_inner_ball_evolution_below (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (r R T M : ℝ) (hr : 0 < r) (hrR : r < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ M)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT u0 (fun _ _ _ => 0) u) :
    ∃ (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) r))
      (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) r) 0 T),
      ((v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)] (u0 : PParabolic.Space n → ℝ)) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall r)
        (PParabolic.Analysis.isBounded_euclideanBall r) hp hT v0 (fun _ _ _ => 0) v ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v t x ∧ v t x ≤ M) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), v t x ≤ u t x) := by
  obtain ⟨v0,v,hv0,hv,hvb,_hunique⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_inner_ball_evolution n hn p hp r R T M hr hrR.le hT u0 hbound
  have hUD : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall R := fun _ hx => hx.trans hrR
  have hb0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v0 x ∧ v0 x ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUD hbound,hv0] with x hx heq
    exact heq.symm ▸ hx
  have horder := PParabolic.Regularity.Internal.LocalEnergy.Singular.nested_ball_comparison n hn p hp
    r R hr hrR T hT M M v0 u0 v u hb0 hbound hv hu (hv0.mono fun _ hx => hx.le)
  exact ⟨v0,v,hv0,hv,hvb,horder⟩

end Wiener.LocalEnergy.Singular.Lower
