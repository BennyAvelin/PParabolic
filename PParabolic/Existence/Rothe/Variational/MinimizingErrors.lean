/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.StepMinimizer
public import Mathlib.Topology.Order.LiminfLimsup
namespace Wiener
end Wiener


/-! The midpoint Cauchy argument for arbitrary vanishing minimizing errors. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- No particular choice, monotonicity or rate of the errors is needed. The
source's positive decreasing errors are a special case of this result. -/
theorem _root_.PParabolic.Existence.Internal.step_minimizing_errors_cauchy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) {α : ℝ}
    (hα : ∀ w : PParabolic.FunctionSpaces.EnergySpace p D, α ≤ PParabolic.Existence.Internal.stepFunctional p h q f w)
    (z : ℕ → PParabolic.FunctionSpaces.EnergySpace p D) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hz : ∀ k, PParabolic.Existence.Internal.stepFunctional p h q f (z k) ≤ α + ε k) :
    CauchySeq (fun k => (z k).value) ∧ CauchySeq (fun k => (z k).gradient) := by
  let Q : ℕ × ℕ → ℝ := fun jk => ‖(z jk.1).value - (z jk.2).value‖ ^ 2 / (8 * h)
  let G : ℕ × ℕ → ℝ := fun jk => ∫ x,
    PParabolic.Analysis.Internal.euclideanMidpointDefect p ((z jk.1).gradient x) ((z jk.2).gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hQ (jk : ℕ × ℕ) : 0 ≤ Q jk := div_nonneg (sq_nonneg _) (by positivity)
  have hG (jk : ℕ × ℕ) : 0 ≤ G jk :=
    integral_nonneg (fun x => PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p _ _)
  have hdef (jk : ℕ × ℕ) : Q jk + G jk ≤
      (ε jk.1 + ε jk.2) / 2 :=
    PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le_of_errors hDopen hDbounded h q hf hα
      (z jk.1) (z jk.2) (hz jk.1) (hz jk.2)
  have he : Tendsto (fun jk : ℕ × ℕ =>
      (ε jk.1 + ε jk.2) / 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, zero_div] using!
      ((hε.comp tendsto_fst).add
        (hε.comp tendsto_snd)).div_const (2 : ℝ)
  have hQt : Tendsto Q (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hQ
      (fun jk => by linarith only [hdef jk, hG jk])
  have hGt : Tendsto G (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hG
      (fun jk => by linarith only [hdef jk, hQ jk])
  obtain ⟨E, hEbound⟩ := hε.bddAbove_range
  have hE : ∃ B : ℝ, ∀ k, ∫ x,
      ‖(z k).gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ B := by
    refine ⟨p.val * (α + E + ‖q‖ ^ 2 / h +
      2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ), ?_⟩
    intro k
    apply PParabolic.Existence.Internal.gradient_energy_le_of_stepFunctional_le hDbounded hh q hf (z k)
    have hk : α + ε k ≤ α + E := by
      have hkε := hEbound (Set.mem_range_self k)
      linarith only [hkε]
    exact (hz k).trans hk
  refine ⟨?_, PParabolic.Existence.Internal.cauchySeq_energy_gradient_of_euclidean_midpoint_defect_tendsto_zero p z hE hGt⟩
  apply PParabolic.Existence.Internal.cauchySeq_of_quadratic_step_midpoint_defect_tendsto_zero hh q
  apply hQt.congr
  intro jk
  exact (PParabolic.Existence.Internal.quadratic_step_midpoint_identity h q (z jk.1).value (z jk.2).value).symm

/-- The quantitative gradient estimate has one constant chosen before the
domain, data, near-minimizing sequence, energy bound and errors. -/
theorem _root_.PParabolic.Existence.Internal.exists_step_minimizing_gradient_estimate {n : ℕ}
    (p : PParabolic.Exponent) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set (PParabolic.Space n)) (_hDopen : IsOpen D)
      (_hDbounded : Bornology.IsBounded D) (h : ℝ) (_hh : 0 < h)
      (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ)
      (_hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (α : ℝ)
      (_hα : ∀ w : PParabolic.FunctionSpaces.EnergySpace p D, α ≤ PParabolic.Existence.Internal.stepFunctional p h q f w)
      (z : ℕ → PParabolic.FunctionSpaces.EnergySpace p D) (ε : ℕ → ℝ)
      (_hz : ∀ k, PParabolic.Existence.Internal.stepFunctional p h q f (z k) ≤ α + ε k)
      (K : ℝ) (_hK : ∀ k, ∫ x, ‖(z k).gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ K)
      (j k : ℕ),
      ‖(z j).gradient - (z k).gradient‖ ^ p.val ≤
        2 * K * δ + (C / 2) * (ε j + ε k) := by
  obtain ⟨C, hC, hest⟩ := PParabolic.Existence.Internal.exists_gradient_midpoint_estimate (n := n) p δ hδ
  refine ⟨C, hC, ?_⟩
  intro D ho hb h hh q M f hf α hα z ε hz K hK j k
  apply hest D (z j).gradient (z k).gradient K (ε j) (ε k) (hK j) (hK k)
  have hmid := PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le_of_errors ho hb h q hf hα
    (z j) (z k) (hz j) (hz k)
  have hquad : 0 ≤ ‖(z j).value - (z k).value‖ ^ 2 / (8 * h) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith only [hmid, hquad]

/-- Every sequence with convergent real functional values is uniformly bounded
in H and in its gradient p-energy; in particular every minimizing sequence is. -/
theorem _root_.PParabolic.Existence.Internal.step_sequence_bounds_of_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (z : ℕ → PParabolic.FunctionSpaces.EnergySpace p D) {α : ℝ}
    (hz : Tendsto (fun k => PParabolic.Existence.Internal.stepFunctional p h q f (z k)) atTop (𝓝 α)) :
    ∃ B K : ℝ, ∀ k,
      ‖(z k).value‖ ≤ B ∧ (∫ x, ‖(z k).gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ K := by
  obtain ⟨L, hL⟩ := hz.bddAbove_range
  refine ⟨Real.sqrt (8 * h *
    (L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ)),
    p.val * (L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ), ?_⟩
  intro k
  have hk : PParabolic.Existence.Internal.stepFunctional p h q f (z k) ≤ L := hL (Set.mem_range_self k)
  exact ⟨Real.le_sqrt_of_sq_le
    (PParabolic.Existence.Internal.value_norm_sq_le_of_stepFunctional_le hDbounded hh q hf (z k) hk),
    PParabolic.Existence.Internal.gradient_energy_le_of_stepFunctional_le hDbounded hh q hf (z k) hk⟩

end Wiener
