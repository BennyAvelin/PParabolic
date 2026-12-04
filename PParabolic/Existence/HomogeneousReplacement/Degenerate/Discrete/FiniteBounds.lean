/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.DualEstimates
public import Mathlib.Algebra.BigOperators.Fin
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Finite-index energy telescoping, without extending the actual finite chain. -/

public section
open MeasureTheory
namespace Wiener.Replacement

/-- Prefix cells are the literal cells preceding a knot. -/
@[expose] def _root_.PParabolic.Existence.Internal.Replacement.precedingCells {K : ℕ} (j : Fin (K + 1)) : Finset (Fin K) :=
  Finset.univ.filter (fun k => k.val < j.val)

private theorem precedingCells_zero (K : ℕ) : PParabolic.Existence.Internal.Replacement.precedingCells (0 : Fin (K + 1)) = ∅ := by
  ext k
  simp [PParabolic.Existence.Internal.Replacement.precedingCells]

private theorem precedingCells_succ {K : ℕ} (k : Fin K) :
    PParabolic.Existence.Internal.Replacement.precedingCells k.succ = insert k (PParabolic.Existence.Internal.Replacement.precedingCells k.castSucc) := by
  ext i
  simp only [PParabolic.Existence.Internal.Replacement.precedingCells, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_succ, Fin.val_castSucc, Finset.mem_insert, Fin.ext_iff]
  omega

theorem _root_.PParabolic.Existence.Internal.Replacement.precedingCells_last (K : ℕ) : PParabolic.Existence.Internal.Replacement.precedingCells (Fin.last K) = Finset.univ := by
  ext k
  simp only [PParabolic.Existence.Internal.Replacement.precedingCells, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_last, k.isLt]

/-- Every prefix follows by summing the proved one-cell inequality. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.finite_energy_prefix {K : ℕ} (A : Fin (K + 1) → ℝ)
    (J V L : Fin K → ℝ)
    (hstep : ∀ k, A k.succ + J k + V k ≤ A k.castSucc + L k) :
    ∀ j, A j + (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, J k) + (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, V k) ≤
      A 0 + ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k := by
  apply Fin.induction
  · rw [Wiener.Replacement.precedingCells_zero]
    simp only [Finset.sum_empty, add_zero, le_refl]
  · intro k hk
    have hnot : k ∉ PParabolic.Existence.Internal.Replacement.precedingCells k.castSucc := by
      simp only [PParabolic.Existence.Internal.Replacement.precedingCells, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_castSucc, lt_self_iff_false, not_false_eq_true]
    rw [Wiener.Replacement.precedingCells_succ, Finset.sum_insert hnot, Finset.sum_insert hnot,
      Finset.sum_insert hnot]
    linarith only [hk, hstep k]

/-- A power bound chosen solely by p, before any spaces or fields. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_discrete_power_constant (p : PParabolic.Exponent) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      ((x + y) ^ (p.val - 1) + x ^ (p.val - 1) + z) ^ p.conjugate ≤
        E * (x ^ p.val + y ^ p.val + z ^ p.conjugate) := by
  have hc : 1 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.lt
  have addpow {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
      (x + y) ^ r ≤ (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨x, hx⟩ : NNReal) (⟨y, hy⟩ : NNReal) hr
  let B : ℝ := (2 : ℝ) ^ (p.conjugate - 1)
  let P : ℝ := (2 : ℝ) ^ (p.val - 1)
  have hB : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  refine ⟨B * B * (P + 1) + B, by positivity, fun x y z hx hy hz => ?_⟩
  have hA : 0 ≤ (x + y) ^ (p.val - 1) := Real.rpow_nonneg (add_nonneg hx hy) _
  have hS : 0 ≤ x ^ (p.val - 1) := Real.rpow_nonneg hx _
  have hsum := addpow (add_nonneg hA hS) hz hc.le
  have hpair := mul_le_mul_of_nonneg_left (addpow hA hS hc.le) hB
  rw [PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate p (add_nonneg hx hy), PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate p hx] at hpair
  have hE := mul_le_mul_of_nonneg_left (addpow hx hy p.one_lt.le) (mul_nonneg hB hB)
  have hx0 := Real.rpow_nonneg hx p.val
  have hy0 := Real.rpow_nonneg hy p.val
  have hz0 := Real.rpow_nonneg hz p.conjugate
  have he₁ := mul_nonneg (by positivity : 0 ≤ B * B * (P + 1)) hz0
  have he₂ := mul_nonneg (mul_nonneg hB hB) hy0
  have he₃ := mul_nonneg hB (add_nonneg hx0 hy0)
  change _ ≤ B * _ at hsum
  change _ ≤ B * (B * _) at hpair
  change B * B * (x + y) ^ p.val ≤ B * B * (P * _) at hE
  linarith only [hsum, hpair, hE, he₁, he₂, he₃]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Consume the proved shifted energy identity with one p-only Young constant. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.averagedEuler_energy_of_young (p : PParabolic.Exponent) (hp : 2 < p.val) (C : ℝ)
    (hY : ∀ M r : ℝ, 0 ≤ M → 0 ≤ r →
      M * r ≤ (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * r ^ p.val + C * M ^ p.conjugate)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V)
    (heq : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) :
    (1 / 2 : ℝ) * ‖Q z‖ ^ 2 + (1 / 2 : ℝ) * ‖Q z - q‖ ^ 2 +
      (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖z‖ ^ p.val ≤
      (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ^ p.conjugate := by
  have he := PParabolic.Existence.Internal.Replacement.averagedEuler_energy_identity p G Q hh q f a z heq
  have hc := PParabolic.Existence.Internal.Replacement.lpShiftedFlux_coercive p hp a (G z)
  rw [G.norm_map] at hc
  have hw : -inner ℝ f (Q z) ≤ ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ * ‖z‖ :=
    (neg_le_abs _).trans ((PParabolic.Existence.Internal.Replacement.stepLoad Q f).le_opNorm z)
  have hy := hY ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ‖z‖ (norm_nonneg _) (norm_nonneg _)
  have hw' := mul_le_mul_of_nonneg_left (hw.trans hy) hh.le
  have hc' := mul_le_mul_of_nonneg_left hc hh.le
  linarith only [he, hw', hc']

/-- Consume the actual V-star norm bound with a carrier-independent constant. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.stepTimeDerivative_power_of_constant (p : PParabolic.Exponent) (E : ℝ)
    (hE : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      ((x + y) ^ (p.val - 1) + x ^ (p.val - 1) + z) ^ p.conjugate ≤
        E * (x ^ p.val + y ^ p.val + z ^ p.conjugate))
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V)
    (heq : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) :
    ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z‖ ^ p.conjugate ≤
      E * (‖a‖ ^ p.val + ‖z‖ ^ p.val + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ^ p.conjugate) := by
  have ht := PParabolic.Existence.Internal.Replacement.norm_stepTimeDerivative_le p G Q h q f a z heq
  have ha := Real.rpow_le_rpow (norm_nonneg (a + G z)) (norm_add_le a (G z))
    (sub_nonneg.mpr p.one_lt.le)
  rw [G.norm_map] at ha
  have hn : ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z‖ ≤
      (‖a‖ + ‖z‖) ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ :=
    ht.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
  have hc : 0 ≤ p.conjugate := le_trans zero_le_one
    (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le
  exact (Real.rpow_le_rpow (norm_nonneg _) hn hc).trans
    (hE _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))

end Wiener.Replacement
