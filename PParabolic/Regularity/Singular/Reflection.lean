/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.CapOrder
public import PParabolic.Regularity.Singular.Reflection.Pairwise
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Exact energy reflection on the actual continuous L² source path.
Universal spatial Lebesgue
points remove plane-dependent null sets; no joint continuity is used. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

-- The standing singular upper exponent remains in the exact source type,
-- although spatial reflection itself is valid more generally.
set_option linter.unusedVariables false in
/-- Every actual closed-time slice has the source Cartesian AE reflection order. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_reflection_pairwise
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R) : Set (PParabolic.Space n))) (M : ℝ)
    (h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), 0 ≤ u0 x ∧ u0 x ≤ M)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
      (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
      hT u0 (fun _ _ _ => 0) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R},
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u t x ≤ u t y := by
  intro t
  apply PParabolic.Regularity.Internal.LocalEnergy.Singular.ValueLp.ae_pairwise_le_of_cap_order hR (u t)
  intro e he a ha
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_cap_order n hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
    R T hR hT u0 M h0 hs u hu e he a ha t

set_option linter.unusedVariables false in
/-- The source annular essential supremum is bounded by the inner essential
infimum on every actual closed-time slice, including both endpoints. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_reflection_essSup_le_essInf
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R) : Set (PParabolic.Space n))) (M : ℝ)
    (h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), 0 ≤ u0 x ∧ u0 x ≤ M)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
      (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
      hT u0 (fun _ _ _ => 0) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      essSup (fun x : PParabolic.Space n => u t x)
        (volume.restrict {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}) ≤
      essInf (fun y : PParabolic.Space n => u t y) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (n := n) (PParabolic.euclideanBall (6*R)) 0 T 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hbounds := hu.interval_invariant (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow) hT hreaction h0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  intro t
  apply PParabolic.Regularity.Internal.LocalEnergy.Singular.ValueLp.essSup_le_essInf_of_cap_order (lt_of_lt_of_le (by decide : 0 < 2) hn) hR (u t) (hbounds t)
  intro e he a ha
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_cap_order n hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
    R T hR hT u0 M h0 hs u hu e he a ha t

end Wiener.LocalEnergy.Singular
