/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.IntervalPreservation
public import PParabolic.Equation.Evolution.ClippedReactionSigns
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution


/-! Clipped bounds for an original given solution and its given joint representatives.
The source coefficient N and ceiling are arbitrary reals. The source interval
for ψ forces either a nonnegative ceiling or zero spatial measure. Reaction
nonincrease supplies the endpoint signs without a sign assumption on N.
-/

public section
open MeasureTheory Filter

namespace Wiener.Evolution

/-- The literal clipped law and zero initial datum imply both the completed-product
bound for the same supplied representatives and the bound at every closed time.
No energy identity, sign of N, or measurability of ψ is an additional premise. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.clipped_bounds
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T M : ℝ} (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u)
    (hu0 : u0 = 0)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G)
    {a N : ℝ} {ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a)
    (hclip : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      g y.1 y.2 s = N * max (ψ y.1 y.2 - max s 0) 0) :
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ U y ∧ U y ≤ a ∧ g y.1 y.2 (U y) = N * max (ψ y.1 y.2 - U y) 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a) := by
  have halt := PParabolic.Existence.Internal.Evolution.nonneg_bound_or_spatialMeasure_eq_zero_of_spaceTime hbt hb hψ
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a := by
    rcases halt with ha | hzero
    · rw [hu0]
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
      rw [hx]
      exact ⟨le_rfl, ha⟩
    · simp only [hzero, ae_zero, Filter.eventually_bot]
  rcases halt with ha | hzero
  · have hsigns := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_clipped_endpoint_signs (hg := hg) ha (hψ.mono fun _ hy => hy.2) hclip)
    have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y.1 y.2 0 :=
      hsigns.mono fun _ hy => hy.2.1
    have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, g y.1 y.2 a ≤ 0 :=
      hsigns.mono fun _ hy => hy.1.le
    refine ⟨?_, h.interval_invariant hp hbt hg hi hg0 hga⟩
    have hbound := h.interval_invariant_joint hp hbt hg hi hg0 hga hrep
    filter_upwards [hbound, hclip] with y hy hform
    refine ⟨hy.1, hy.2, ?_⟩
    rw [hform (U y), max_eq_left hy.1]
  · have hcylinder : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T = 0 := by
      change (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0
      rw [hzero, Measure.zero_prod]
    constructor
    · simp only [hcylinder, ae_zero, Filter.eventually_bot]
    · intro t
      simp only [hzero, ae_zero, Filter.eventually_bot]

end Wiener.Evolution
