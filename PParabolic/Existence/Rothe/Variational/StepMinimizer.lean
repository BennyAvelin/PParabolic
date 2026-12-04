/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.StepFunctionalBounds
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceClosure
public import PParabolic.Analysis.MinimizingSequence
namespace Wiener
end Wiener


/-! Attainment of the literal Euler functional by midpoint-Cauchy minimization. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- Near-minimizers of the actual functional are Cauchy in both actual classes.
The uniform gradient energy and vanishing midpoint defects are proved here. -/
theorem _root_.PParabolic.Existence.Internal.step_minimizing_sequence_cauchy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) {α : ℝ}
    (hα : ∀ w : PParabolic.FunctionSpaces.EnergySpace p D, α ≤ PParabolic.Existence.Internal.stepFunctional p h q f w)
    (z : ℕ → PParabolic.FunctionSpaces.EnergySpace p D)
    (hz : ∀ k, PParabolic.Existence.Internal.stepFunctional p h q f (z k) ≤ α + PParabolic.Analysis.Internal.minimizingError k) :
    CauchySeq (fun k => (z k).value) ∧ CauchySeq (fun k => (z k).gradient) := by
  let Q : ℕ × ℕ → ℝ := fun jk => ‖(z jk.1).value - (z jk.2).value‖ ^ 2 / (8 * h)
  let G : ℕ × ℕ → ℝ := fun jk => ∫ x,
    PParabolic.Analysis.Internal.euclideanMidpointDefect p ((z jk.1).gradient x) ((z jk.2).gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hQ (jk : ℕ × ℕ) : 0 ≤ Q jk := div_nonneg (sq_nonneg _) (by positivity)
  have hG (jk : ℕ × ℕ) : 0 ≤ G jk :=
    integral_nonneg (fun x => PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p _ _)
  have hdef (jk : ℕ × ℕ) : Q jk + G jk ≤
      (PParabolic.Analysis.Internal.minimizingError jk.1 + PParabolic.Analysis.Internal.minimizingError jk.2) / 2 :=
    PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le_of_errors hDopen hDbounded h q hf hα
      (z jk.1) (z jk.2) (hz jk.1) (hz jk.2)
  have he : Tendsto (fun jk : ℕ × ℕ =>
      (PParabolic.Analysis.Internal.minimizingError jk.1 + PParabolic.Analysis.Internal.minimizingError jk.2) / 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, zero_div] using!
      ((PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_fst).add
        (PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_snd)).div_const (2 : ℝ)
  have hQt : Tendsto Q (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hQ
      (fun jk => by linarith only [hdef jk, hG jk])
  have hGt : Tendsto G (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hG
      (fun jk => by linarith only [hdef jk, hQ jk])
  have hE : ∃ B : ℝ, ∀ k, ∫ x,
      ‖(z k).gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ B := by
    refine ⟨p.val * (α + 1 + ‖q‖ ^ 2 / h +
      2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ), ?_⟩
    intro k
    apply PParabolic.Existence.Internal.gradient_energy_le_of_stepFunctional_le hDbounded hh q hf (z k)
    have hk : α + PParabolic.Analysis.Internal.minimizingError k ≤ α + 1 := by
      linarith only [PParabolic.Analysis.Internal.minimizingError_le_one k]
    exact (hz k).trans hk
  refine ⟨?_, PParabolic.Existence.Internal.cauchySeq_energy_gradient_of_euclidean_midpoint_defect_tendsto_zero p z hE hGt⟩
  apply PParabolic.Existence.Internal.cauchySeq_of_quadratic_step_midpoint_defect_tendsto_zero hh q
  apply hQt.congr
  intro jk
  exact (PParabolic.Existence.Internal.quadratic_step_midpoint_identity h q (z jk.1).value (z jk.2).value).symm

/-- The original functional attains its infimum on the actual energy graph.
The minimizing sequence, bounds, Cauchy control, admissible limit and functional
continuity are all produced internally from the original reaction data. -/
theorem _root_.PParabolic.Existence.Internal.exists_step_minimizer
    {n : ℕ} [NeZero n] {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∃ w : PParabolic.FunctionSpaces.EnergySpace p D, ∀ v : PParabolic.FunctionSpaces.EnergySpace p D,
      PParabolic.Existence.Internal.stepFunctional p h q f w ≤ PParabolic.Existence.Internal.stepFunctional p h q f v := by
  let : Nonempty (PParabolic.FunctionSpaces.EnergySpace p D) := ⟨PParabolic.FunctionSpaces.EnergySpace.zero p D⟩
  let J := PParabolic.Existence.Internal.stepFunctional p h q f
  have hb := PParabolic.Existence.Internal.stepFunctional_bddBelow (p := p) hDbounded hh q hf
  have hα (v : PParabolic.FunctionSpaces.EnergySpace p D) : sInf (Set.range J) ≤ J v :=
    csInf_le hb (Set.mem_range_self _)
  obtain ⟨z, hz, hzt⟩ := PParabolic.Analysis.Internal.exists_minimizing_sequence J hb
  have hc := PParabolic.Existence.Internal.step_minimizing_sequence_cauchy hDopen hDbounded hh q hf hα z
    (fun k => (hz k).2)
  obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.EnergySpace.exists_limit_of_cauchy
    hDopen hDbounded p z hc.1 hc.2
  have hJlim := PParabolic.Existence.Internal.tendsto_stepFunctional hDbounded h q hf hwv hwg
  have hw : J w = sInf (Set.range J) := tendsto_nhds_unique hJlim hzt
  exact ⟨w, fun v => hw.le.trans (hα v)⟩

end Wiener
