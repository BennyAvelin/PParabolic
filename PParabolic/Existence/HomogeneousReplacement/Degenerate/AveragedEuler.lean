/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedLp
public import PParabolic.Analysis.MinimizingSequence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Complete minimization of the shifted cell functional for literal linear
coefficients. The gradient map is an isometry and the value map is continuous;
actual Dirichlet/time-cell coefficients are supplied in CellEuler. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Replacement

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact one-step functional, with arbitrary previous H datum and positive
scalar load. Its Euler equation therefore has negative forcing. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.averagedStepFunctional (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V) : ℝ :=
  ‖Q z - q‖ ^ 2 / (2 * h) + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G z) + inner ℝ f (Q z)

private theorem quadratic_load_lower_bound {h : ℝ} (hh : 0 < h) (q f u : H) :
    -(h * ‖f‖ ^ 2 / 2 + ‖f‖ * ‖q‖) ≤
      ‖u - q‖ ^ 2 / (2 * h) + inner ℝ f u := by
  have ht : ‖u‖ ≤ ‖u - q‖ + ‖q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u - q) q
  have hi : -(‖f‖ * ‖u‖) ≤ inner ℝ f u := neg_le_of_abs_le (abs_real_inner_le_norm f u)
  have hm := mul_le_mul_of_nonneg_left ht (norm_nonneg f)
  have hi' := (neg_le_neg hm).trans hi
  have hhi := mul_le_mul_of_nonneg_left hi' hh.le
  have hs := sq_nonneg (‖u - q‖ - h * ‖f‖)
  apply (mul_le_mul_iff_right₀ hh).mp
  field_simp
  nlinarith only [hs, hhi]

/-- The functional is bounded below without any norm of the rough shift. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V) :
    (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * ‖z‖ ^ p.val -
      (h * ‖f‖ ^ 2 / 2 + ‖f‖ * ‖q‖) ≤ PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a z := by
  have he := PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_coercive p hp a (G z)
  rw [G.norm_map] at he
  have hq := Wiener.Replacement.quadratic_load_lower_bound hh q f (Q z)
  dsimp only [PParabolic.Existence.Internal.Replacement.averagedStepFunctional]
  linarith only [he, hq]

theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_averagedStepFunctional (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    Continuous (PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a) :=
  (((Q.continuous.sub continuous_const).norm.pow 2).div_const (2 * h) |>.add
    ((PParabolic.Existence.Internal.Replacement.continuous_lpShiftedEnergy p a).comp G.continuous)).add
    (continuous_const.inner Q.continuous)

private theorem quadratic_midpoint_identity (h : ℝ) (q u v : H) :
    (‖u - q‖ ^ 2 / (2 * h) + ‖v - q‖ ^ 2 / (2 * h)) / 2 -
      ‖(1 / 2 : ℝ) • (u + v) - q‖ ^ 2 / (2 * h) = ‖u - v‖ ^ 2 / (8 * h) := by
  have hp := parallelogram_law_with_norm ℝ (u - q) (v - q)
  have hm : (1 / 2 : ℝ) • (u + v) - q = (1 / 2 : ℝ) • ((u - q) + (v - q)) := by module
  have hd : (u - q) - (v - q) = u - v := by abel
  rw [hd] at hp
  rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
  linear_combination -hp / (8 * h)

/-- The full objective controls the actual V midpoint distance, uniformly in a. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.averagedStepFunctional_midpoint_coercive (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (u v : V) :
    ((PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * (1 / 2 : ℝ) ^ p.val) * ‖u - v‖ ^ p.val ≤
      (PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a u + PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a v) / 2 -
        PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a ((1 / 2 : ℝ) • (u + v)) := by
  have he := PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_midpoint_coercive p hp a (G u) (G v)
  rw [← G.map_sub, G.norm_map] at he
  have hq := Wiener.Replacement.quadratic_midpoint_identity h q (Q u) (Q v)
  have hn : 0 ≤ ‖Q u - Q v‖ ^ 2 / (8 * h) :=
    div_nonneg (sq_nonneg _) (by positivity)
  simp only [PParabolic.Existence.Internal.Replacement.averagedStepFunctional, map_smul, map_add, inner_smul_right, inner_add_right]
  linarith only [he, hq, hn]

/-- The minimizing sequence and its actual admissible limit are produced inside
the proof. No minimizer, compactness or shifted estimate is assumed. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_averagedStep_minimizer [CompleteSpace V] (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    ∃ z : V, ∀ v : V,
      PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a z ≤ PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a v := by
  let J := PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a
  have hb : BddBelow (Set.range J) := by
    refine ⟨-(h * ‖f‖ ^ 2 / 2 + ‖f‖ * ‖q‖), ?_⟩
    rintro _ ⟨v, rfl⟩
    have hc := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound p hp G Q hh q f a v
    have hn := mul_nonneg (div_nonneg (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p).le p.pos.le)
      (Real.rpow_nonneg (norm_nonneg v) p.val)
    linarith only [hc, hn]
  obtain ⟨zs, hzs, hJ⟩ := PParabolic.Analysis.Internal.exists_minimizing_sequence J hb
  let δ := (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * (1 / 2 : ℝ) ^ p.val
  have hδ : 0 < δ := mul_pos (div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hbound (i j : ℕ) : δ * ‖zs i - zs j‖ ^ p.val ≤
      (PParabolic.Analysis.Internal.minimizingError i + PParabolic.Analysis.Internal.minimizingError j) / 2 := by
    have hm := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_midpoint_coercive p hp G Q hh q f a (zs i) (zs j)
    have hl : sInf (Set.range J) ≤ J ((1 / 2 : ℝ) • (zs i + zs j)) :=
      csInf_le hb (Set.mem_range_self _)
    have hi := (hzs i).2
    have hj := (hzs j).2
    linarith only [hm, hl, hi, hj]
  have he : Tendsto (fun ij : ℕ × ℕ =>
      (PParabolic.Analysis.Internal.minimizingError ij.1 + PParabolic.Analysis.Internal.minimizingError ij.2) / 2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, zero_div] using!
      ((PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_fst).add
        (PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_snd)).div_const (2 : ℝ)
  have hc : CauchySeq zs := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hs := he.eventually_lt_const (mul_pos hδ (Real.rpow_pos_of_pos hε p.val))
    have hs' : ∀ᶠ ij : ℕ × ℕ in atTop, dist (zs ij.1) (zs ij.2) < ε := by
      rw [← Filter.prod_atTop_atTop_eq]
      filter_upwards [hs] with ij hij
      rw [dist_eq_norm]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le p.pos).mp
        ((mul_lt_mul_iff_right₀ hδ).mp ((hbound ij.1 ij.2).trans_lt hij))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self.mp hs'
    exact ⟨N, fun i hi j hj => hN i j hi hj⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have hlim := (PParabolic.Existence.Internal.Replacement.continuous_averagedStepFunctional p G Q h q f a).tendsto z |>.comp hz
  have hzJ : J z = sInf (Set.range J) := tendsto_nhds_unique hlim hJ
  exact ⟨z, fun v => hzJ.le.trans (csInf_le hb (Set.mem_range_self v))⟩

/-- The literal first variation on the full V test class. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.hasDerivAt_averagedStepFunctional (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z v : V) :
    HasDerivAt (fun s : ℝ => PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a (z + s • v))
      (h⁻¹ * inner ℝ (Q z - q) (Q v) + PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) +
        inner ℝ f (Q v)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => Q z + s • Q v - q) (Q v) 0 := by
    simpa only [id_eq, one_smul] using!
      (((hasDerivAt_id (0 : ℝ)).smul_const (Q v)).const_add (Q z)).sub_const q
  have hquad := hline.norm_sq.div_const (2 * h)
  have hload : HasDerivAt (fun s : ℝ => inner ℝ f (Q z) + s * inner ℝ f (Q v))
      (inner ℝ f (Q v)) 0 := by
    simpa only [id_eq, one_mul] using!
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ f (Q v))).const_add (inner ℝ f (Q z))
  have hd := (hquad.add (PParabolic.Existence.Internal.Replacement.hasDerivAt_lpShiftedEnergy p a (G z) (G v))).add hload
  convert! hd using 1
  · funext s
    simp only [PParabolic.Existence.Internal.Replacement.averagedStepFunctional, map_add, map_smul, inner_add_right, inner_smul_right, Pi.add_apply]
  · simp only [zero_smul, add_zero, div_eq_mul_inv, mul_inv_rev]
    ring

/-- Complete existence of a cell solution with the negative forcing sign.
All tests are in V, and the nonlinear term is an actual continuous dual. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_averagedEuler_step [CompleteSpace V] (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    ∃ z : V, (∀ w : V, PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a z ≤
      PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a w) ∧
      ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v) := by
  obtain ⟨z, hz⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedStep_minimizer p hp G Q hh q f a
  refine ⟨z, hz, fun v => ?_⟩
  have hm : IsLocalMin (fun s : ℝ => PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a (z + s • v)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [zero_smul, add_zero] using hz (z + s • v)
  have hv := hm.hasDerivAt_eq_zero (PParabolic.Existence.Internal.Replacement.hasDerivAt_averagedStepFunctional p G Q h q f a z v)
  linarith only [hv]

/-- Uniqueness among all solutions of the Euler equation, not just minimizers. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.averagedEuler_step_unique (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ)
    (z w : V)
    (hz : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v))
    (hw : ∀ v : V, h⁻¹ * inner ℝ (Q w - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G w) (G v) = -inner ℝ f (Q v)) : z = w := by
  have hez := hz (z - w)
  have hew := hw (z - w)
  have hm := PParabolic.Existence.Internal.Replacement.lpShiftedFlux_uniform_monotonicity p hp a (G z) (G w)
  rw [← G.map_sub, G.norm_map] at hm
  have hpair : inner ℝ (Q z - q) (Q (z - w)) - inner ℝ (Q w - q) (Q (z - w)) =
      ‖Q (z - w)‖ ^ 2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, ← Q.map_sub, real_inner_self_eq_norm_sq]
  have he : h⁻¹ * ‖Q (z - w)‖ ^ 2 +
      (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G (z - w)) - PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G w) (G (z - w))) = 0 := by
    rw [← hpair]
    linarith only [hez, hew]
  have hnonneg := mul_nonneg (inv_nonneg.mpr hh.le) (sq_nonneg ‖Q (z - w)‖)
  have hzero : PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖z - w‖ ^ p.val ≤ 0 := by
    linarith only [hm, he, hnonneg]
  have hn : ‖z - w‖ ^ p.val ≤ 0 :=
    by nlinarith only [hzero, PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p]
  have heq : ‖z - w‖ ^ p.val = 0 := le_antisymm hn (Real.rpow_nonneg (norm_nonneg _) _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) p.pos.ne').mp heq))

/-- Exact energy identity for a produced step, including its nonnegative jump. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.averagedEuler_energy_identity (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V)
    (heq : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) :
    (1 / 2 : ℝ) * ‖Q z‖ ^ 2 + (1 / 2 : ℝ) * ‖Q z - q‖ ^ 2 +
      h * PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G z) =
      (1 / 2 : ℝ) * ‖q‖ ^ 2 - h * inner ℝ f (Q z) := by
  have ht := heq z
  have hi : inner ℝ (Q z - q) (Q z) =
      (‖Q z‖ ^ 2 - ‖q‖ ^ 2 + ‖Q z - q‖ ^ 2) / 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hs := norm_sub_sq_real (Q z) q
    have hc := real_inner_comm q (Q z)
    linarith only [hs, hc]
  rw [hi] at ht
  have ht' := congrArg (fun r : ℝ => h * r) ht
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at ht'
  linarith only [ht']

end Wiener.Replacement
