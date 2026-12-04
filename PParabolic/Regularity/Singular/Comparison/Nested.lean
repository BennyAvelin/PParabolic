/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Nested-ball comparison for homogeneous energy solutions. The conclusion
orders every closed-time L² slice, including both endpoints, without joint
continuity. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution Comparison

/-- An inner zero-Dirichlet homogeneous energy solution lies below the outer
one whenever their original nonnegative bounded initial data are ordered on
the inner ball. Both endpoints are included without joint continuity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.nested_ball_comparison
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (r s : ℝ) (_hr : 0 < r) (_hrs : r < s) (T : ℝ) (hT : 0 < T)
    (a A : ℝ) (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall r)) (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall s))
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall r) 0 T) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall s) 0 T) :
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), 0 ≤ v0 x ∧ v0 x ≤ a) →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall s), 0 ≤ u0 x ∧ u0 x ≤ A) →
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r)
      hp hT v0 (fun _ _ _ => 0) v →
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall s) (PParabolic.Analysis.isBounded_euclideanBall s)
      hp hT u0 (fun _ _ _ => 0) u →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), v0 x ≤ u0 x) →
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), v t x ≤ u t x := by
  intro _hv0 hu0 hv hu hi
  have hUD : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall s :=
    fun _ hx => lt_trans hx _hrs
  obtain ⟨zv, dv, hvW⟩ := hv.2
  obtain ⟨zu, du, huW⟩ := hu.2
  have hU := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrict_homogeneous_witness (hoU := PParabolic.Analysis.isOpen_euclideanBall r)
    (hbU := PParabolic.Analysis.isBounded_euclideanBall r) hp hUD huW
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) s) 0 T 0
      (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => abs_zero.le, antitone_const⟩⟩
  have hbound := hu.interval_invariant hp hT hg hu0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r),
        0 ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u).interior t x := by
    apply Eventually.of_forall
    intro t
    filter_upwards [ae_mono (Measure.restrict_mono hUD le_rfl)
      (hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)), PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)]
      with x hx hrestrict
    exact hx.1.trans_eq hrestrict.symm
  have hi' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r),
      v (PParabolic.FunctionSpaces.Evolution.initialTime hT) x ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u) (PParabolic.FunctionSpaces.Evolution.initialTime hT) x := by
    rw [hv.1]
    filter_upwards [hi, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u (PParabolic.FunctionSpaces.Evolution.initialTime hT))]
      with x hx hrestrict
    change v0 x ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u (PParabolic.FunctionSpaces.Evolution.initialTime hT)) x
    rw [hrestrict, hu.1]
    exact hx
  have hcmp := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le hp hT hvW hU.1 hU.2 hun hi'
  intro t
  filter_upwards [hcmp t, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u t)] with x hx hrestrict
  exact hx.trans_eq hrestrict

end Wiener.LocalEnergy.Singular
