/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
namespace Wiener
end Wiener


/-!
# The quadratic term of an implicit Euler step

The common shift is arbitrary previous data in L². The midpoint defect has
coefficient `1 / (8 * h)`. These lemmas do not assume or produce a minimizer of
the full energy.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- The quadratic term of the one-step energy, with arbitrary previous L² data. -/
def _root_.PParabolic.Existence.Internal.quadraticStepEnergy {n : ℕ} {D : Set (PParabolic.Space n)}
    (h : ℝ) (q z : PParabolic.FunctionSpaces.ValueLp D) : ℝ := ‖z - q‖ ^ 2 / (2 * h)

/-- Scaling the copied common-shift identity gives the Euler coefficient. -/
private theorem quadratic_step_integral_midpoint_identity
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g q : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hq : MemLp q 2 μ) (h : ℝ) :
    ((∫ x, (f x - q x) ^ 2 ∂μ) / (2 * h) +
        (∫ x, (g x - q x) ^ 2 ∂μ) / (2 * h)) / 2 -
        (∫ x, (((f x + g x) / 2) - q x) ^ 2 ∂μ) / (2 * h) =
      (∫ x, (f x - g x) ^ 2 ∂μ) / (8 * h) := by
  have hid := PParabolic.Analysis.Internal.quadratic_midpoint_defect_common_shift_identity hf hg hq
  calc
    _ = (1 / (2 * h)) *
        (((∫ x, (f x - q x) ^ 2 ∂μ) + (∫ x, (g x - q x) ^ 2 ∂μ)) / 2 -
          (∫ x, (((f x + g x) / 2) - q x) ^ 2 ∂μ)) := by ring
    _ = _ := by rw [hid]; ring

private theorem integral_sq_coe_eq_norm_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    (∫ x, (u x) ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [pow_two]

private theorem integral_sq_sub_eq_norm_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℝ 2 μ) :
    (∫ x, (u x - v x) ^ 2 ∂μ) = ‖u - v‖ ^ 2 := by
  rw [← integral_sq_coe_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx]
  rfl

/-- The Euler quadratic midpoint identity on the actual L² class carrier. -/
theorem _root_.PParabolic.Existence.Internal.quadratic_step_midpoint_identity
    {n : ℕ} {D : Set (PParabolic.Space n)} (h : ℝ) (q u v : PParabolic.FunctionSpaces.ValueLp D) :
    (PParabolic.Existence.Internal.quadraticStepEnergy h q u + PParabolic.Existence.Internal.quadraticStepEnergy h q v) / 2 -
        PParabolic.Existence.Internal.quadraticStepEnergy h q ((1 / 2 : ℝ) • (u + v)) =
      ‖u - v‖ ^ 2 / (8 * h) := by
  have hid := Wiener.quadratic_step_integral_midpoint_identity
    (Lp.memLp u) (Lp.memLp v) (Lp.memLp q) h
  have hmid :
      (∫ x, (((u x + v x) / 2) - q x) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ‖(1 / 2 : ℝ) • (u + v) - q‖ ^ 2 := by
    rw [← Wiener.integral_sq_coe_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • (u + v)) q,
      Lp.coeFn_smul (1 / 2 : ℝ) (u + v), Lp.coeFn_add u v] with x hsub hsmul hadd
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hadd]
    simp only [Pi.add_apply]
    congr 1
    ring
  rw [Wiener.integral_sq_sub_eq_norm_sq u q, Wiener.integral_sq_sub_eq_norm_sq v q,
    Wiener.integral_sq_sub_eq_norm_sq u v, hmid] at hid
  exact hid

/-- Positive step size makes the exact quadratic midpoint defect nonnegative. -/
private theorem quadratic_step_midpoint_nonneg
    {n : ℕ} {D : Set (PParabolic.Space n)} {h : ℝ} (hh : 0 < h) (q u v : PParabolic.FunctionSpaces.ValueLp D) :
    0 ≤ (PParabolic.Existence.Internal.quadraticStepEnergy h q u + PParabolic.Existence.Internal.quadraticStepEnergy h q v) / 2 -
      PParabolic.Existence.Internal.quadraticStepEnergy h q ((1 / 2 : ℝ) • (u + v)) := by
  rw [PParabolic.Existence.Internal.quadratic_step_midpoint_identity]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Vanishing quadratic energy defects force the actual value classes to be
Cauchy. The full minimization proof must separately produce the defect limit. -/
theorem _root_.PParabolic.Existence.Internal.cauchySeq_of_quadratic_step_midpoint_defect_tendsto_zero
    {n : ℕ} {D : Set (PParabolic.Space n)} {h : ℝ} (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) (z : ℕ → PParabolic.FunctionSpaces.ValueLp D)
    (hdefect : Tendsto (fun jk : ℕ × ℕ =>
      (PParabolic.Existence.Internal.quadraticStepEnergy h q (z jk.1) + PParabolic.Existence.Internal.quadraticStepEnergy h q (z jk.2)) / 2 -
        PParabolic.Existence.Internal.quadraticStepEnergy h q ((1 / 2 : ℝ) • (z jk.1 + z jk.2)))
      (atTop ×ˢ atTop) (𝓝 0)) : CauchySeq z := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  have hden : 0 < 8 * h := by positivity
  have hsmall := hdefect.eventually_lt_const
    (by positivity : 0 < ε ^ 2 / (8 * h))
  have hdist : ∀ᶠ jk : ℕ × ℕ in atTop ×ˢ atTop, dist (z jk.1) (z jk.2) < ε := by
    filter_upwards [hsmall] with jk hjk
    rw [PParabolic.Existence.Internal.quadratic_step_midpoint_identity] at hjk
    have hsq : ‖z jk.1 - z jk.2‖ ^ 2 < ε ^ 2 :=
      (div_lt_div_iff_of_pos_right hden).mp hjk
    rw [dist_eq_norm]
    nlinarith only [hsq, norm_nonneg (z jk.1 - z jk.2), hε]
  have hdist' : ∀ᶠ jk : ℕ × ℕ in atTop, dist (z jk.1) (z jk.2) < ε := by
    simpa only [Filter.prod_atTop_atTop_eq] using hdist
  obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self.mp hdist'
  exact ⟨N, fun j hj k hk => hN j k hj hk⟩

end Wiener
