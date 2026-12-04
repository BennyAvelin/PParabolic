/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Existence.Reaction.IntervalPreservation
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer

/-! Literal and clipped penalty solutions agree when the clipped path stays in its range. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Obstacle.Internal.Evolution.Penalty

/-- (manuscript, `lem:penalty`): a clipped penalty solution
with zero initial data preserves the interval `[0,a]` and hence also solves
the corresponding literal, unclipped penalty equation. -/
theorem literal_solution_of_clipped_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : PParabolic.IsEnergyExponent n p) {b T : ℝ} (hbt : b < T)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a) ∧
    PParabolic.IsCauchyDirichletSolution hn p ho hb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u := by
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) := by
    constructor
    · constructor
      · intro s
        have hc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s) := by
          unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
          exact continuous_const.mul ((hψ.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).sub continuous_const |>.max continuous_const)
        exact hc.measurable.nullMeasurable
      · exact Filter.Eventually.of_forall (fun _ => continuous_const.mul
          ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
    · apply Filter.Eventually.of_forall
      intro y
      constructor
      · intro s
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact max_le ((sub_le_self _ (le_max_right s 0)).trans (hψbounds _).2) ha
      · intro s t hst
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) (Nat.cast_nonneg N)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧
        (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 at hx
    rw [hx]
    exact ⟨le_rfl, ha⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 :=
    Filter.Eventually.of_forall (fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    apply Filter.Eventually.of_forall
    intro y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha, max_eq_right (sub_nonpos.mpr (hψbounds (y.1, y.2.val)).2), mul_zero]
  have hbounds := hu.interval_invariant hp hbt hg hi hg0 hga
  obtain ⟨hinit, z, d, hw⟩ := hu
  have heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, ((N : ℝ) * max (ψ (x, t.val) -
          PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hw.2.2.2.2,
      Filter.Eventually.of_forall (fun t => hbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
      with t he hsign
    intro v
    rw [he v]
    apply integral_congr_ae
    filter_upwards [hsign] with x hx
    rcases hx with ⟨hx, _⟩
    change 0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t :
      PParabolic.FunctionSpaces.ValueLp D) x at hx
    change (N : ℝ) * max (ψ (x, t.val) - max
      ((PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.FunctionSpaces.ValueLp D) x) 0) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x = _
    rw [max_eq_left hx]
  refine ⟨hbounds, hinit, z, d, ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, heq⟩⟩

/-- (manuscript, `lem:penalty`): every solution of the literal
penalty equation is nonnegative, satisfies the clipped equation, and equals
any selected clipped solution with its clipped uniqueness property. -/
theorem clipped_solution_and_eq_of_literal {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : PParabolic.IsEnergyExponent n p) {b T : ℝ} (hbt : b < T) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (huniq : ∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v → v = u)
    (w : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hw : PParabolic.IsCauchyDirichletSolution hn p ho hb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) w) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w t x) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) w ∧
    w = u := by
  obtain ⟨hnonneg, hclipped⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped
      hn p D ho hb hp b T hbt N ψ w hw
  exact ⟨hnonneg, hclipped, huniq w hclipped⟩

end PParabolic.Obstacle.Internal.Evolution.Penalty
