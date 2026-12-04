/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.Existence
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Extension of a homogeneous energy solution to a longer finite horizon. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Singular.Lower

/-- Assuming a short-horizon solution (`hu`), there is a solution on any larger
finite horizon whose restriction agrees with `hu`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_ball_evolution_extension (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R T S : ℝ) (hR : 0 < R) (hT : 0 < T) (hTS : T ≤ S)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT u0 (fun _ _ _ => 0) u) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 S,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hT.trans_le hTS) u0 (fun _ _ _ => 0) v ∧
      v.restrictHorizon hTS = u := by
  have hzero (Q : ℝ) : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (PParabolic.euclideanBall (n := n) R) 0 Q 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  obtain ⟨v,hv,_houtputs,_hunique⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) 0 S (hT.trans_le hTS) 0
      (fun _ _ _ => 0) (hzero S) u0
  have hshort := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.restrictHorizon hT hTS hv
  exact ⟨v,hv,PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hT (hzero T) hshort hu⟩

end Wiener.LocalEnergy.Singular.Lower
