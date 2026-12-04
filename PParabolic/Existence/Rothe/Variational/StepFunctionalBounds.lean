/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.StepFunctional
public import PParabolic.Equation.Operator.Reaction.ReactionEnergy
namespace Wiener
end Wiener


/-! Coercive bounds and full midpoint domination for the literal Euler functional. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

private theorem quadratic_sub_linear_lower_bound
    {n : ℕ} {D : Set (PParabolic.Space n)} {h : ℝ} (hh : 0 < h)
    (q z : PParabolic.FunctionSpaces.ValueLp D) (A : ℝ) :
    ‖z‖ ^ 2 / (8 * h) - ‖q‖ ^ 2 / h - 2 * h * A ^ 2 ≤
      PParabolic.Existence.Internal.quadraticStepEnergy h q z - A * ‖z‖ := by
  have htri : ‖z‖ ≤ ‖z - q‖ + ‖q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - q) q
  have hsq : ‖z‖ ^ 2 ≤ 2 * ‖z - q‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
    have hh' := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ ‖z - q‖ + ‖q‖)).2 htri
    nlinarith only [hh', sq_nonneg (‖z - q‖ - ‖q‖)]
  have hyoung := sq_nonneg (‖z‖ - 4 * h * A)
  dsimp [PParabolic.Existence.Internal.quadraticStepEnergy]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 8 * h)).mp
  field_simp
  nlinarith only [hsq, hyoung, sq_nonneg ‖q‖]

/-- Both integral terms in the actual functional are integrable under the source hypotheses. -/
theorem _root_.PParabolic.Existence.Internal.stepFunctional_terms_integrable
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (z : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => ‖z.gradient x‖ ^ p.val) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (z.value x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  exact ⟨PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp z.gradient),
    (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) (Lp.memLp z.value))⟩

/-- Strong convergence of both actual classes preserves the literal functional. -/
theorem _root_.PParabolic.Existence.Internal.tendsto_stepFunctional {ι : Type*} {l : Filter ι}
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {zs : ι → PParabolic.FunctionSpaces.EnergySpace p D} {z : PParabolic.FunctionSpaces.EnergySpace p D}
    (hv : Tendsto (fun k => (zs k).value) l (𝓝 z.value))
    (hg : Tendsto (fun k => (zs k).gradient) l (𝓝 z.gradient)) :
    Tendsto (fun k => PParabolic.Existence.Internal.stepFunctional p h q f (zs k)) l (𝓝 (PParabolic.Existence.Internal.stepFunctional p h q f z)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hq := (PParabolic.Existence.Internal.continuous_quadraticStepEnergy h q).tendsto z.value |>.comp hv
  have hp := (PParabolic.Existence.Internal.tendsto_gradient_energy p hg).div_const p.val
  have hr := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_continuous (hf := hf)).tendsto z.value |>.comp hv
  simpa only [PParabolic.Existence.Internal.stepFunctional, PParabolic.Equation.Internal.reactionEnergy, Function.comp_def] using! (hq.add hp).sub hr

/-- The literal functional has the source coercive lower bound, with constants
 depending only on the actual data and the finite spatial measure. -/
theorem _root_.PParabolic.Existence.Internal.stepFunctional_coercive_lower_bound
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (z : PParabolic.FunctionSpaces.EnergySpace p D) :
    ‖z.value‖ ^ 2 / (8 * h) +
        (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val -
      ‖q‖ ^ 2 / h - 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ≤
        PParabolic.Existence.Internal.stepFunctional p h q f z := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let A := |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ)
  have hA : A ^ 2 = M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ := by
    dsimp [A]
    rw [mul_pow, sq_abs, Real.sq_sqrt (measureReal_nonneg)]
  have hreaction : (∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (z.value x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      A * ‖z.value‖ := by
    have hr := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_abs_le (hf := hf) z.value)
    rw [← Real.sqrt_eq_rpow] at hr
    exact (le_abs_self _).trans hr
  have hquad := Wiener.quadratic_sub_linear_lower_bound hh q z.value A
  rw [hA] at hquad
  dsimp only [PParabolic.Existence.Internal.stepFunctional]
  linarith only [hquad, hreaction]

/-- In particular, the literal functional has a finite lower bound on its range. -/
theorem _root_.PParabolic.Existence.Internal.stepFunctional_bddBelow
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    BddBelow (Set.range (PParabolic.Existence.Internal.stepFunctional p h q f)) := by
  refine ⟨-‖q‖ ^ 2 / h - 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hc := PParabolic.Existence.Internal.stepFunctional_coercive_lower_bound hDbounded hh q hf z
  have hv : 0 ≤ ‖z.value‖ ^ 2 / (8 * h) := div_nonneg (sq_nonneg _) (by positivity)
  have hg : 0 ≤ (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val :=
    div_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)) p.pos.le
  simp only [neg_div]
  linarith only [hc, hv, hg]

/-- Every sublevel has a uniform bound on the actual Euclidean gradient energy. -/
theorem _root_.PParabolic.Existence.Internal.gradient_energy_le_of_stepFunctional_le
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (z : PParabolic.FunctionSpaces.EnergySpace p D)
    {L : ℝ} (hz : PParabolic.Existence.Internal.stepFunctional p h q f z ≤ L) :
    (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      p.val * (L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) := by
  have hc := PParabolic.Existence.Internal.stepFunctional_coercive_lower_bound hDbounded hh q hf z
  have hv : 0 ≤ ‖z.value‖ ^ 2 / (8 * h) := div_nonneg (sq_nonneg _) (by positivity)
  have hgrad : (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val ≤
      L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ := by
    linarith only [hc, hv, hz]
  exact (div_le_iff₀ p.pos).mp hgrad |>.trans_eq (mul_comm _ _)

/-- Every sublevel also bounds the squared actual scalar L2 value norm. -/
theorem _root_.PParabolic.Existence.Internal.value_norm_sq_le_of_stepFunctional_le
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (z : PParabolic.FunctionSpaces.EnergySpace p D)
    {L : ℝ} (hz : PParabolic.Existence.Internal.stepFunctional p h q f z ≤ L) :
    ‖z.value‖ ^ 2 ≤ 8 * h *
      (L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) := by
  have hc := PParabolic.Existence.Internal.stepFunctional_coercive_lower_bound hDbounded hh q hf z
  have hg : 0 ≤ (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val :=
    div_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)) p.pos.le
  have hval : ‖z.value‖ ^ 2 / (8 * h) ≤
      L + ‖q‖ ^ 2 / h + 2 * h * M ^ 2 * (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ := by
    linarith only [hc, hg, hz]
  exact (div_le_iff₀ (by positivity : 0 < 8 * h)).mp hval |>.trans_eq (mul_comm _ _)

/-- Full functional convexity dominates the quadratic and normalized Euclidean
 midpoint defects simultaneously, using an actual admissible graph midpoint. -/
theorem _root_.PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    ‖u.value - v.value‖ ^ 2 / (8 * h) +
      (∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (u.gradient x) (v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (PParabolic.Existence.Internal.stepFunctional p h q f u + PParabolic.Existence.Internal.stepFunctional p h q f v) / 2 -
        PParabolic.Existence.Internal.stepFunctional p h q f (PParabolic.FunctionSpaces.EnergySpace.smul (1 / 2 : ℝ) (PParabolic.FunctionSpaces.EnergySpace.add hDopen u v)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hq := PParabolic.Existence.Internal.quadratic_step_midpoint_identity h q u.value v.value
  have hg := PParabolic.Existence.Internal.gradient_energy_midpoint_identity p u.gradient v.gradient
  have hr := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_midpoint_concave (hf := hf) u.value v.value)
  simp only [PParabolic.Existence.Internal.stepFunctional, PParabolic.FunctionSpaces.EnergySpace.value_smul, PParabolic.FunctionSpaces.EnergySpace.value_add,
    PParabolic.FunctionSpaces.EnergySpace.gradient_smul, PParabolic.FunctionSpaces.EnergySpace.gradient_add]
  rw [← hq, ← hg]
  change _ ≤ _
  dsimp only [PParabolic.Equation.Internal.reactionEnergy] at hr
  simp only [one_div] at hr ⊢
  linarith only [hr]

/-- A lower bound and two actual minimizing errors produce the exact combined
 midpoint bound used in the Cauchy argument. -/
theorem _root_.PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le_of_errors
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {α e₁ e₂ : ℝ} (hα : ∀ z : PParabolic.FunctionSpaces.EnergySpace p D, α ≤ PParabolic.Existence.Internal.stepFunctional p h q f z)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) (hu : PParabolic.Existence.Internal.stepFunctional p h q f u ≤ α + e₁)
    (hv : PParabolic.Existence.Internal.stepFunctional p h q f v ≤ α + e₂) :
    ‖u.value - v.value‖ ^ 2 / (8 * h) +
      (∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (u.gradient x) (v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (e₁ + e₂) / 2 := by
  have hmid := PParabolic.Existence.Internal.stepFunctional_midpoint_defect_le hDopen hDbounded h q hf u v
  have hlow := hα (PParabolic.FunctionSpaces.EnergySpace.smul (1 / 2 : ℝ) (PParabolic.FunctionSpaces.EnergySpace.add hDopen u v))
  linarith only [hmid, hlow, hu, hv]

end Wiener
