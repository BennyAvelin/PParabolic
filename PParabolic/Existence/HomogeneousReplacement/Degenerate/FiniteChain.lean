/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.StepEstimates
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Finite-prefix shifted Euler chains. Each cell has its own actual measured
Lp carrier and rough shift. The exact equations are constructed recursively,
then telescoped without any averaged-lift substitution. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Replacement

variable {α : Type*} [MeasurableSpace α] {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Construction of an entire chain from the proved one-step solver. Cell
measures and shifted fields may vary at every step. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_averagedEuler_chain [CompleteSpace V] (p : PParabolic.Exponent) (hp : 2 < p.val)
    (μ : ℕ → Measure α) (G : ∀ k, V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (μ k))
    (Q : V →L[ℝ] H) {h : ℝ} (hh : 0 < h) (q : H)
    (f : ℕ → H) (a : ∀ k, Lp (PParabolic.HilbertVec n) p.q (μ k)) :
    ∃ z : ℕ → V, ∀ k : ℕ,
      (∀ w : V, PParabolic.Existence.Internal.Replacement.averagedStepFunctional p (G k) Q h (if k = 0 then q else Q (z (k - 1)))
        (f k) (a k) (z k) ≤ PParabolic.Existence.Internal.Replacement.averagedStepFunctional p (G k) Q h
          (if k = 0 then q else Q (z (k - 1))) (f k) (a k) w) ∧
      ∀ v : V, h⁻¹ * inner ℝ (Q (z k) - (if k = 0 then q else Q (z (k - 1)))) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (a k) (G k (z k)) (G k v) = -inner ℝ (f k) (Q v) := by
  classical
  have hex (k : ℕ) (q₀ : H) := PParabolic.Existence.Internal.Replacement.exists_averagedEuler_step p hp (G k) Q hh q₀ (f k) (a k)
  choose next hnext using hex
  let z : ℕ → V := fun k => Nat.rec (next 0 q) (fun j prev => next (j + 1) (Q prev)) k
  refine ⟨z, fun k => ?_⟩
  cases k with
  | zero => simpa only [z, Nat.rec_zero, ite_true] using hnext 0 q
  | succ k =>
    simpa only [z, Nat.rec_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
      hnext (k + 1) (Q (z k))

/-- Exact energy telescope, retaining both jump work and the actual unaveraged
shifted flux paired with the step gradient. -/
private theorem averagedEuler_energy_telescope (p : PParabolic.Exponent)
    (μ : ℕ → Measure α) (G : ∀ k, V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (μ k))
    (Q : V →L[ℝ] H) {h : ℝ} (hh : 0 < h) (q : H)
    (f : ℕ → H) (a : ∀ k, Lp (PParabolic.HilbertVec n) p.q (μ k)) (z : ℕ → V) (K : ℕ)
    (heq : ∀ k < K, ∀ v : V,
      h⁻¹ * inner ℝ (Q (z k) - (if k = 0 then q else Q (z (k - 1)))) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (a k) (G k (z k)) (G k v) = -inner ℝ (f k) (Q v)) :
    (1 / 2 : ℝ) * ‖(if K = 0 then q else Q (z (K - 1)))‖ ^ 2 +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
        ‖Q (z k) - (if k = 0 then q else Q (z (k - 1)))‖ ^ 2) +
      h * (∑ k ∈ Finset.range K, PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (a k) (G k (z k)) (G k (z k))) =
      (1 / 2 : ℝ) * ‖q‖ ^ 2 - h * (∑ k ∈ Finset.range K, inner ℝ (f k) (Q (z k))) := by
  induction K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, ite_true, mul_zero, add_zero, sub_zero]
  | succ K ih =>
    have hprev := ih (fun k hk => heq k (Nat.lt_succ_of_lt hk))
    have hstep := PParabolic.Existence.Internal.Replacement.averagedEuler_energy_identity p (G K) Q hh
      (if K = 0 then q else Q (z (K - 1))) (f K) (a K) (z K)
      (heq K (Nat.lt_succ_self K))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    linarith only [hprev, hstep]

/-- The summed uniform bound has a p-only constant chosen before all cells,
shifts and forcing data. It holds for every finite prefix. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_averagedEuler_prefix_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (_hp : 2 < p.val)
      (μ : ℕ → Measure α) (G : ∀ k, V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (μ k))
      (Q : V →L[ℝ] H) (h : ℝ), 0 < h → ∀ (q : H)
      (f : ℕ → H) (a : ∀ k, Lp (PParabolic.HilbertVec n) p.q (μ k)) (z : ℕ → V) (K : ℕ),
      (∀ k < K, ∀ v : V,
        h⁻¹ * inner ℝ (Q (z k) - (if k = 0 then q else Q (z (k - 1)))) (Q v) +
          PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (a k) (G k (z k)) (G k v) = -inner ℝ (f k) (Q v)) →
      (1 / 2 : ℝ) * ‖(if K = 0 then q else Q (z (K - 1)))‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
          ‖Q (z k) - (if k = 0 then q else Q (z (k - 1)))‖ ^ 2) +
        (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * (∑ k ∈ Finset.range K, ‖z k‖ ^ p.val) ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * h *
          (∑ k ∈ Finset.range K, ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (f k)‖ ^ p.conjugate) := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Replacement.exists_shifted_young_constant p
  refine ⟨C, hC, fun hp μ G Q h hh q f a z K heq => ?_⟩
  have hid := Wiener.Replacement.averagedEuler_energy_telescope p μ G Q hh q f a z K heq
  have hwork := Finset.sum_le_sum (s := Finset.range K) fun k _ =>
    (neg_le_abs (inner ℝ (f k) (Q (z k)))).trans
      (((PParabolic.Existence.Internal.Replacement.stepLoad Q (f k)).le_opNorm (z k)).trans
        (hY ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (f k)‖ ‖z k‖ (norm_nonneg _) (norm_nonneg _)))
  have hcoerc := Finset.sum_le_sum (s := Finset.range K) fun k _ =>
    PParabolic.Existence.Internal.Replacement.lpShiftedFlux_coercive p hp (a k) (G k (z k))
  simp only [(G _).norm_map] at hcoerc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at hwork hcoerc
  have hw := mul_le_mul_of_nonneg_left hwork hh.le
  have hc := mul_le_mul_of_nonneg_left hcoerc hh.le
  linarith only [hid, hw, hc]

end Wiener.Replacement
