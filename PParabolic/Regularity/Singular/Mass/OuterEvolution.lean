/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Regularity.Singular.Mass.Initial
public import PParabolic.Regularity.Singular.Comparison.Source
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The actual B12R solution with the original supported datum extended by zero. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_outer_evolution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R : ℝ) (hR : 0 < R)
    (T : ℝ) (hT : 0 < T) (a : ℝ)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R))) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T)
    (hb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ a)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u) :
    ∃ (w0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (12*R))) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (12*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (12*R)), 0 ≤ w0 x ∧ w0 x ≤ max a 0) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (12*R))
        (PParabolic.Analysis.isBounded_euclideanBall (12*R)) hp hT w0 (fun _ _ _ => 0) w ∧
      (∫ x in PParabolic.euclideanBall (12*R), w0 x) = (∫ x in PParabolic.euclideanBall R, u0 x) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), u t x ≤ w t x := by
  let D := PParabolic.euclideanBall (n := n) (6*R)
  let E := PParabolic.euclideanBall (n := n) (12*R)
  have hDE : D ⊆ E := by
    intro x hx
    change PParabolic.spatialLength x < 12*R
    have hh : PParabolic.spatialLength x < 6*R := hx
    linarith only [hh,hR]
  have hD : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall (6*R)).measurableSet
  have hrestrict : (PParabolic.FunctionSpaces.spatialMeasure E).restrict D = PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_restrict hD,inter_eq_left.mpr hDE]
  have hmem : MemLp (D.indicator (u0 : PParabolic.Space n → ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure E) := by
    rw [memLp_indicator_iff_restrict hD.nullMeasurableSet,hrestrict]
    exact Lp.memLp u0
  let w0 := hmem.toLp (D.indicator (u0 : PParabolic.Space n → ℝ))
  have hw0 : (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] D.indicator (u0 : PParabolic.Space n → ℝ) :=
    hmem.coeFn_toLp
  have hbi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, x ∈ D → 0 ≤ u0 x ∧ u0 x ≤ a := by
    apply (ae_restrict_iff' hD).mp
    rw [hrestrict]
    exact hb
  have hwb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, 0 ≤ w0 x ∧ w0 x ≤ max a 0 := by
    filter_upwards [hw0,hbi] with x hx hbx
    rw [hx]
    by_cases hxin : x ∈ D
    · rw [indicator_of_mem hxin]
      exact ⟨(hbx hxin).1,(hbx hxin).2.trans (le_max_left _ _)⟩
    · rw [indicator_of_notMem hxin]
      exact ⟨le_rfl,le_max_right _ _⟩
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction E 0 T 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => abs_zero.le, antitone_const⟩⟩
  obtain ⟨w,hw,_hextra,_hunique⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hp E (PParabolic.Analysis.isOpen_euclideanBall (12*R)) (PParabolic.Analysis.isBounded_euclideanBall (12*R))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by positivity)) 0 T hT 0
    (fun _ _ _ => 0) hzero w0
  have hmass : (∫ x in PParabolic.euclideanBall (12*R), w0 x) = ∫ x in PParabolic.euclideanBall R, u0 x := by
    change (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure E) = _
    rw [integral_congr_ae hw0,integral_indicator hD,hrestrict]
    simpa only [mul_one] using PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_initial_cutoff_integral hR u0 hs
      (χ := fun _ => 1) (fun _ _ => rfl)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u0 x ≤ w0 x := by
    filter_upwards [ae_mono (Measure.restrict_mono hDE le_rfl) hw0,
      ae_restrict_mem hD] with x hx hxin
    rw [hx,indicator_of_mem hxin]
  have hcmp := PParabolic.Regularity.Internal.LocalEnergy.Singular.six_twelve_ball_comparison n hn p hp R hR T hT a (max a 0)
    u0 w0 u w hb hwb hu hw hi
  exact ⟨w0,w,hwb,hw,hmass,hcmp⟩

end Wiener.LocalEnergy.Singular
