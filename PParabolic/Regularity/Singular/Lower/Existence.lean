/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Construction of an actual auxiliary zero-boundary solution on an inner ball.
The datum is the genuine L2 restriction, and the required ball charts are proved. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- Assuming bounded nonnegative initial data (`hbound`) on an outer ball,
there is a unique homogeneous energy solution on any positive-radius ball with
radius at most the outer radius, with the restricted initial datum and the
same bounds. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_inner_ball_evolution (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (r R T M : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ M) :
    ∃ (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) r))
      (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) r) 0 T),
      (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)] (u0 : PParabolic.Space n → ℝ) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall r)
        (PParabolic.Analysis.isBounded_euclideanBall r) hp hT v0 (fun _ _ _ => 0) v ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v t x ∧ v t x ≤ M) ∧
      (∀ w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) r) 0 T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall r)
          (PParabolic.Analysis.isBounded_euclideanBall r) hp hT v0 (fun _ _ _ => 0) w → w = v) := by
  have hballs : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall R := fun _ hx => hx.trans_le hrR
  have hμ : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) r) ≤ PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) :=
    Measure.restrict_mono hballs le_rfl
  have hmem : MemLp (u0 : PParabolic.Space n → ℝ) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)) :=
    (Lp.memLp u0).mono_measure hμ
  let v0 := hmem.toLp (u0 : PParabolic.Space n → ℝ)
  have hv0 : (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)] (u0 : PParabolic.Space n → ℝ) :=
    hmem.coeFn_toLp
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) r)
      0 T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  obtain ⟨v,hv,_houtputs,hunique⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall r) (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hr) 0 T hT 0 (fun _ _ _ => 0) hzero v0
  have hb0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v0 x ∧ v0 x ≤ M := by
    filter_upwards [ae_mono hμ hbound,hv0] with x hx hx0
    exact hx0.symm ▸ hx
  have hclosed := PParabolic.Existence.Internal.Evolution.HomogeneousBoundsProvider.homogeneous_evolution_bounds
    n hn p hp (PParabolic.euclideanBall r) (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hr) 0 T hT M v0 hb0 v hv
  exact ⟨v0,v,hv0,hv,hclosed,hunique⟩

end Wiener.LocalEnergy.Singular.Lower
