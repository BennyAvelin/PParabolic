/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FiniteChain
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Conjugate-power bounds for the actual V-star affine derivative. Constants
are fixed by p before dimension, cells, rough shifts and forcing. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Replacement

private theorem add_rpow_bound {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    (x + y) ^ r ≤ (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x, hx⟩ : NNReal) (⟨y, hy⟩ : NNReal) hr

/-- Conjugate exponent cancels the actual p-flux power. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate (p : PParabolic.Exponent) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (p.val - 1)) ^ p.conjugate = r ^ p.val := by
  rw [← Real.rpow_mul hr]
  congr 1
  dsimp only [PParabolic.Exponent.conjugate]
  field_simp [(sub_pos.mpr p.one_lt).ne']

variable {α : Type*} [MeasurableSpace α] {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative's full operator norm has the source conjugate-power bound.
The rough shift enters only through its actual cell Lp energy. -/
private theorem exists_stepTimeDerivative_power_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure α)
      (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
      (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V),
      (∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) →
      ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z‖ ^ p.conjugate ≤
        C * (‖a‖ ^ p.val + ‖z‖ ^ p.val + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ^ p.conjugate) := by
  have hp' : 1 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.lt
  let B : ℝ := (2 : ℝ) ^ (p.conjugate - 1)
  let P : ℝ := (2 : ℝ) ^ (p.val - 1)
  have hB : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  refine ⟨B * B * (P + 1) + B, by positivity, fun μ G Q h q f a z heq => ?_⟩
  let A := ‖a + G z‖ ^ (p.val - 1)
  let S := ‖a‖ ^ (p.val - 1)
  let F := ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hS : 0 ≤ S := Real.rpow_nonneg (norm_nonneg _) _
  have hF : 0 ≤ F := norm_nonneg _
  have hnorm := Real.rpow_le_rpow (norm_nonneg (PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z))
    (PParabolic.Existence.Internal.Replacement.norm_stepTimeDerivative_le p G Q h q f a z heq) (le_trans zero_le_one hp'.le)
  have hsum := add_rpow_bound (add_nonneg hA hS) hF hp'.le
  have hpair := add_rpow_bound hA hS hp'.le
  have hpair' := mul_le_mul_of_nonneg_left hpair hB
  have hsum' : ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z‖ ^ p.conjugate ≤
      B * B * ((‖a + G z‖) ^ p.val + ‖a‖ ^ p.val) + B * F ^ p.conjugate := by
    have h := hnorm.trans hsum
    dsimp only [A, S] at hpair'
    rw [PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate p (norm_nonneg _), PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate p (norm_nonneg _)] at hpair'
    dsimp only [B] at hpair'
    dsimp only [B] at ⊢
    linarith only [h, hpair']
  have htri := Real.rpow_le_rpow (norm_nonneg (a + G z)) (norm_add_le a (G z)) p.pos.le
  have hpow := add_rpow_bound (norm_nonneg a) (norm_nonneg (G z)) p.one_lt.le
  rw [G.norm_map] at hpow htri
  have hE : ‖a + G z‖ ^ p.val ≤ P * (‖a‖ ^ p.val + ‖z‖ ^ p.val) :=
    htri.trans hpow
  have hE' := mul_le_mul_of_nonneg_left hE (mul_nonneg hB hB)
  have ha0 := Real.rpow_nonneg (norm_nonneg a) p.val
  have hz0 := Real.rpow_nonneg (norm_nonneg z) p.val
  have hf0 := Real.rpow_nonneg hF p.conjugate
  have hextra₁ := mul_nonneg (by positivity : 0 ≤ B * B * (P + 1)) hf0
  have hextra₂ := mul_nonneg (mul_nonneg hB hB) hz0
  have hextra₃ := mul_nonneg hB (add_nonneg ha0 hz0)
  dsimp only [F] at hsum' hextra₁ hf0
  linarith only [hsum', hE', hextra₁, hextra₂, hextra₃]

/-- Summing the actual per-cell V-star powers gives the discrete dual estimate. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_chain_derivative_power_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ℕ → Measure α)
      (G : ∀ k, V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (μ k)) (Q : V →L[ℝ] H)
      (h : ℝ), 0 ≤ h → ∀ (q : H) (f : ℕ → H)
      (a : ∀ k, Lp (PParabolic.HilbertVec n) p.q (μ k)) (z : ℕ → V) (K : ℕ),
      (∀ k < K, ∀ v : V,
        h⁻¹ * inner ℝ (Q (z k) - (if k = 0 then q else Q (z (k - 1)))) (Q v) +
          PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (a k) (G k (z k)) (G k v) = -inner ℝ (f k) (Q v)) →
      h * (∑ k ∈ Finset.range K,
        ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h (if k = 0 then q else Q (z (k - 1))) (z k)‖ ^ p.conjugate) ≤
      C * (h * (∑ k ∈ Finset.range K, ‖a k‖ ^ p.val) +
        h * (∑ k ∈ Finset.range K, ‖z k‖ ^ p.val) +
        h * (∑ k ∈ Finset.range K, ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (f k)‖ ^ p.conjugate)) := by
  obtain ⟨C, hC, hE⟩ := Wiener.Replacement.exists_stepTimeDerivative_power_constant
    (α := α) (n := n) (V := V) (H := H) p
  refine ⟨C, hC, fun μ G Q h hh q f a z K heq => ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.range K) fun k hk =>
    hE (μ k) (G k) Q h (if k = 0 then q else Q (z (k - 1)))
      (f k) (a k) (z k) (heq k (Finset.mem_range.mp hk))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hb := mul_le_mul_of_nonneg_left hs hh
  linarith only [hb]

end Wiener.Replacement
