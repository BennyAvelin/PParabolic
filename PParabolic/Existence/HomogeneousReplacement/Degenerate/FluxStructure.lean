/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.ShiftedCoercivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PParabolic.Existence.Rothe.Variational.EnergyCalculus
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The flux structure includes the quadratic endpoint. Constants here are
explicit functions of the real exponent alone. -/

public section
noncomputable section
open Set
open scoped Topology
namespace Wiener.Replacement

/-- The literal radial flux is the identity at the quadratic exponent. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two {n : ℕ} (p : PParabolic.Exponent) (hp : p.val = 2)
    (x : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p x = x := by
  simp only [PParabolic.Equation.pFlux, hp, sub_self, Real.rpow_zero, one_smul]

/-- Uniform monotonicity on the entire source range, including p=2. -/
private theorem pFlux_uniform_monotonicity_of_two_le {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 ≤ p.val) (x y : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖x - y‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  rcases hp.eq_or_lt with h | h
  · have hp2 := h.symm
    rw [PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p hp2, PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p hp2,
      real_inner_self_eq_norm_sq, hp2, Real.rpow_two]
    have hc : PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p = (1 / 2 : ℝ) := by
      simp only [PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant, hp2, sub_self, Real.rpow_zero, mul_one]
    rw [hc]
    nlinarith only [sq_nonneg ‖x - y‖]
  · exact PParabolic.Equation.Internal.Replacement.pFlux_uniform_monotonicity p h x y

/-- The scalar radial factor gains one power from the smaller vector norm.
This estimate does not differentiate the norm at the origin. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.smaller_mul_rpow_sub_le {a b r : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hr : 0 ≤ r) :
    b * (a ^ r - b ^ r) ≤ r * a ^ r * (a - b) := by
  have hd (t : ℝ) (ht : t ∈ Icc b a) :
      HasDerivWithinAt (fun t : ℝ => b * t ^ r) (b * (r * t ^ (r - 1))) (Icc b a) t := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id t).rpow_const (p := r)
        (Or.inl (lt_of_lt_of_le hb ht.1).ne')).const_mul b).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ico b a) :
      ‖b * (r * t ^ (r - 1))‖ ≤ r * a ^ r := by
    have ht0 := lt_of_lt_of_le hb ht.1
    have hta : t ^ r ≤ a ^ r := Real.rpow_le_rpow ht0.le ht.2.le hr
    have hbt : b * t ^ (r - 1) ≤ t ^ r := by
      rw [Real.rpow_sub_one ht0.ne', ← mul_div_assoc]
      apply (div_le_iff₀ ht0).mpr
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right ht.1 (Real.rpow_nonneg ht0.le r)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      b * (r * t ^ (r - 1)) = r * (b * t ^ (r - 1)) := by ring
      _ ≤ r * t ^ r := mul_le_mul_of_nonneg_left hbt hr
      _ ≤ r * a ^ r := mul_le_mul_of_nonneg_left hta hr
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound a (right_mem_Icc.mpr hba)
  have hnonneg : 0 ≤ b * a ^ r - b * b ^ r := by
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hb.le hba hr) hb.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at h
  simpa only [mul_sub] using h

private theorem pFlux_difference_growth_ordered {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 ≤ p.val) (x y : PParabolic.HilbertVec n) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ := by
  have hr : 0 ≤ p.val - 2 := sub_nonneg.mpr hp
  by_cases hy : y = 0
  · subst y
    rw [PParabolic.Equation.Internal.pFlux_zero, sub_zero, norm_zero, add_zero, sub_zero, PParabolic.Equation.Internal.norm_pFlux]
    have he : ‖x‖ ^ (p.val - 1) = ‖x‖ ^ (p.val - 2) * ‖x‖ := by
      calc
        _ = ‖x‖ ^ ((p.val - 2) + 1) := by congr 1; ring
        _ = _ := by
          rw [Real.rpow_add' (norm_nonneg x) (by linarith only [hp]), Real.rpow_one]
    rw [he]
    have hC : 1 ≤ p.val - 1 := by linarith only [hp]
    calc
      _ ≤ (p.val - 1) * (‖x‖ ^ (p.val - 2) * ‖x‖) :=
        le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hC
      _ = _ := (mul_assoc _ _ _).symm
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hpowers : ‖y‖ ^ (p.val - 2) ≤ ‖x‖ ^ (p.val - 2) :=
    Real.rpow_le_rpow (norm_nonneg _) hxy hr
  have hR : ‖x‖ ^ (p.val - 2) ≤ (‖x‖ + ‖y‖) ^ (p.val - 2) :=
    Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) hr
  have hscalar := PParabolic.Existence.Internal.Replacement.smaller_mul_rpow_sub_le hy0 hxy hr
  have hscalar' : (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) * ‖y‖ ≤
      (p.val - 2) * (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ := by
    calc
      _ = ‖y‖ * (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) := mul_comm _ _
      _ ≤ (p.val - 2) * ‖x‖ ^ (p.val - 2) * (‖x‖ - ‖y‖) := hscalar
      _ ≤ (p.val - 2) * ‖x‖ ^ (p.val - 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (norm_sub_norm_le x y)
          (mul_nonneg hr (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR hr) (norm_nonneg _)
  have hsplit : PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y =
      ‖x‖ ^ (p.val - 2) • (x - y) +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y := by
    simp only [PParabolic.Equation.pFlux, smul_sub, sub_smul]
    abel
  calc
    _ = ‖‖x‖ ^ (p.val - 2) • (x - y) +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y‖ := congrArg norm hsplit
    _ ≤ ‖‖x‖ ^ (p.val - 2) • (x - y)‖ +
        ‖(‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y‖ := norm_add_le _ _
    _ = ‖x‖ ^ (p.val - 2) * ‖x - y‖ +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (sub_nonneg.mpr hpowers)]
    _ ≤ (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ +
        (p.val - 2) * (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) hscalar'
    _ = _ := by ring

/-- The local flux-difference bound, including p=2 and zero vectors. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.pFlux_difference_growth {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact Wiener.Replacement.pFlux_difference_growth_ordered p hp x y h
  · rw [norm_sub_rev (PParabolic.Equation.pFlux p x) (PParabolic.Equation.pFlux p y), add_comm ‖x‖ ‖y‖, norm_sub_rev x y]
    exact Wiener.Replacement.pFlux_difference_growth_ordered p hp y x h

/-- Both constants are chosen from p before dimension and either vector. -/
private theorem exists_pFlux_structure_constants (p : PParabolic.Exponent) (hp : 2 ≤ p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (x y : PParabolic.HilbertVec n),
      c * ‖x - y‖ ^ p.val ≤ inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) ∧
      ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤ C * (‖x‖ + ‖y‖) ^ (p.val - 2) * ‖x - y‖ :=
  ⟨PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p, p.val - 1, PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p,
    sub_pos.mpr p.one_lt, fun _ x y =>
      ⟨pFlux_uniform_monotonicity_of_two_le p hp x y, PParabolic.Existence.Internal.Replacement.pFlux_difference_growth p hp x y⟩⟩

/-- A positive pointwise growth constant depending on p alone. -/
@[expose] def _root_.PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant (p : PParabolic.Exponent) : ℝ := (2 : ℝ) ^ (p.val - 1) + 1

theorem _root_.PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant_pos (p : PParabolic.Exponent) : 0 < PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant p :=
  add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by norm_num) _) zero_lt_one

/-- The exact split-power growth used for the rough lift. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.shiftedFlux_growth {n : ℕ} (p : PParabolic.Exponent) (a ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ‖ ≤ PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant p *
      (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) := by
  have hr : 0 ≤ p.val - 1 := (sub_pos.mpr p.one_lt).le
  have hm : 0 ≤ max ‖a‖ ‖ξ‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hnorm : ‖a + ξ‖ ≤ 2 * max ‖a‖ ‖ξ‖ :=
    (norm_add_le a ξ).trans (by
      have ha := le_max_left ‖a‖ ‖ξ‖
      have hξ := le_max_right ‖a‖ ‖ξ‖
      linarith only [ha, hξ])
  have hmax : (max ‖a‖ ‖ξ‖) ^ (p.val - 1) ≤
      ‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1) := by
    rcases le_total ‖a‖ ‖ξ‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : ‖a + ξ‖ ^ (p.val - 1) ≤ (2 : ℝ) ^ (p.val - 1) *
      (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) := by
    calc
      _ ≤ (2 * max ‖a‖ ‖ξ‖) ^ (p.val - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hr
      _ = _ := Real.mul_rpow (by norm_num) hm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)
  calc
    _ ≤ ‖PParabolic.Equation.pFlux p (a + ξ)‖ + ‖PParabolic.Equation.pFlux p a‖ := norm_sub_le _ _
    _ = ‖a + ξ‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) := by rw [PParabolic.Equation.Internal.norm_pFlux, PParabolic.Equation.Internal.norm_pFlux]
    _ ≤ (2 : ℝ) ^ (p.val - 1) * (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) +
        (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) :=
      add_le_add hsum (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant]; ring

private theorem shiftedFlux_strict_monotonicity {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a ξ η : PParabolic.HilbertVec n) (hne : ξ ≠ η) :
    0 < inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ - PParabolic.Equation.Internal.Replacement.shiftedFlux p a η) (ξ - η) := by
  exact (mul_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)).trans_le
      (PParabolic.Equation.Internal.Replacement.shiftedFlux_uniform_monotonicity p hp a ξ η)

/-- The rough Lp lift supplies scalar conjugate-power membership without a
boundedness premise on its gradient. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_norm_gradient_power {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {n : ℕ} (p : PParabolic.Exponent) {a : α → PParabolic.HilbertVec n}
    (ha : MeasureTheory.MemLp a p.q μ) :
    MeasureTheory.MemLp (fun x => ‖a x‖ ^ (p.val - 1))
      (ENNReal.ofReal p.conjugate) μ := by
  simpa only [PParabolic.Equation.Internal.norm_pFlux] using (PParabolic.Equation.Internal.memLp_pFlux p ha).norm

/-- The complete pointwise shifted-structure conjunction, with both constants
chosen before dimension, the rough shift, and the test vectors. -/
private theorem exists_shifted_structure_constants (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (a : PParabolic.HilbertVec n),
      Continuous (PParabolic.Equation.Internal.Replacement.shiftedFlux p a) ∧
      (∀ ξ η, ξ ≠ η → 0 < inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ - PParabolic.Equation.Internal.Replacement.shiftedFlux p a η) (ξ - η)) ∧
      (∀ ξ η, c * ‖ξ - η‖ ^ p.val ≤
        inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ - PParabolic.Equation.Internal.Replacement.shiftedFlux p a η) (ξ - η)) ∧
      (∀ ξ, c * ‖ξ‖ ^ p.val ≤ inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ) ξ) ∧
      (∀ ξ, ‖PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ‖ ≤ C * (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1))) :=
  ⟨PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p, PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant p, PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p,
    PParabolic.Existence.Internal.Replacement.shiftedGrowthConstant_pos p, fun _ a =>
      ⟨PParabolic.Equation.Internal.Replacement.continuous_shiftedFlux p a, shiftedFlux_strict_monotonicity p hp a,
        PParabolic.Equation.Internal.Replacement.shiftedFlux_uniform_monotonicity p hp a, PParabolic.Equation.Internal.Replacement.shiftedFlux_coercive p hp a,
        PParabolic.Existence.Internal.Replacement.shiftedFlux_growth p a⟩⟩

end Wiener.Replacement
