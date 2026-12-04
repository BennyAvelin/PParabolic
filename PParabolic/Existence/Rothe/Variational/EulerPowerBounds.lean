/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerUniform
import Mathlib.Analysis.MeanInequalitiesPow
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Exponent
end Wiener.Exponent


/-! Finite uniform Euler power estimates for the original reaction.
These are weighted finite sums; no time path or Bochner derivative is asserted. -/

public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Wiener

/-- The physical gradient exponent after taking the dual conjugate power. -/
theorem _root_.PParabolic.Exponent.sub_one_mul_conjugate (p : PParabolic.Exponent) :
    (p.val - 1) * p.conjugate = p.val := by
  change (p.val - 1) * (p.val / (p.val - 1)) = p.val
  exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'

/-- Raise the coefficient-one flux bound to the full conjugate power.
The factor is valid also when p < 2, so p' > 2. -/
private theorem euler_dual_rpow_le (p : PParabolic.Exponent) {C M a z : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hbound : z ≤ a ^ (p.val - 1) + C * M) :
    z ^ p.conjugate ≤ (2 : ℝ) ^ (p.conjugate - 1) *
      (a ^ p.val + C ^ p.conjugate * M ^ p.conjugate) := by
  have hc : Real.HolderConjugate p.conjugate p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).symm
  have hsum : (a ^ (p.val - 1) + C * M) ^ p.conjugate ≤
      (2 : ℝ) ^ (p.conjugate - 1) *
        ((a ^ (p.val - 1)) ^ p.conjugate + (C * M) ^ p.conjugate) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨a ^ (p.val - 1), Real.rpow_nonneg ha _⟩ : ℝ≥0)
      (⟨C * M, mul_nonneg hC hM⟩ : ℝ≥0) hc.lt.le
  rw [← Real.rpow_mul ha, p.sub_one_mul_conjugate, Real.mul_rpow hC hM] at hsum
  exact (Real.rpow_le_rpow hz hbound hc.pos.le).trans hsum

/-- Sum the genuine pointwise bound, retaining the exact mesh and forcing powers. -/
private theorem euler_dual_weighted_sum_le (p : PParabolic.Exponent) {K : ℕ}
    {h C M : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (a z : Fin K → ℝ) (ha : ∀ k, 0 ≤ a k) (hz : ∀ k, 0 ≤ z k)
    (hbound : ∀ k, z k ≤ (a k) ^ (p.val - 1) + C * M) :
    h * (∑ k, (z k) ^ p.conjugate) ≤
      (2 : ℝ) ^ (p.conjugate - 1) *
        (h * (∑ k, (a k) ^ p.val) +
          C ^ p.conjugate * ((K : ℝ) * h) * M ^ p.conjugate) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => euler_dual_rpow_le p hC hM (ha k) (hz k) (hbound k))
  have hw := mul_le_mul_of_nonneg_left hs hh
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  convert hw using 1 <;> first | rfl | ring

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)

/-- Every H knot of the same actual finite chain is controlled by its prefix.
The zero prefix uses only the initial H datum. -/
private theorem exists_finite_euler_knot_estimate_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (K : ℕ) (M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
      (f : Fin K → PParabolic.Space n → ℝ → ℝ) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D),
      (∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k)) →
      PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u →
      ∀ k, ‖u k‖ ^ 2 ≤ ‖q‖ ^ 2 + 2 * C * ((K : ℝ) * h) * |M| ^ p.conjugate := by
  obtain ⟨C, hC, hE⟩ := PParabolic.Existence.Internal.exists_finite_dirichlet_euler_estimate_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh K M q f u hf hu k
  have hk : k.val ≤ K := Nat.le_of_lt_succ k.isLt
  obtain ⟨w, _, he⟩ := hE hp h hh k.val M q _ _
    (fun j => hf (j.castLE hk)) (hu.prefix hn ho hb p hp hk)
  have hlast : (Fin.last k.val).castLE (Nat.add_le_add_right hk 1) = k := Fin.ext rfl
  rw [hlast] at he
  have hj : 0 ≤ ∑ j : Fin k.val,
      ‖u (j.succ.castLE (Nat.add_le_add_right hk 1)) -
        u (j.castSucc.castLE (Nat.add_le_add_right hk 1))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ (h / 2) * ∑ j, ‖w j‖ ^ p.val :=
    mul_nonneg (div_nonneg hh.le (by norm_num))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have htime : (k.val : ℝ) * h ≤ (K : ℝ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
  have hforce := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htime hC) (Real.rpow_nonneg (abs_nonneg M) p.conjugate)
  linarith only [he, hj, hv, hforce]

namespace Evolution

/-- Uniform finite power estimates for the actual original-reaction Euler chain.
All constants precede the time interval, mesh and arbitrary L2 initial data.
The dual family acts on every V test by the literal L2 time difference. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_uniform_euler_power_estimate_constants :
    ∃ C₁ C Cδ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (_hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
      (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ),
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g → ∀ (K : ℕ) (hK : 0 < K),
      ∃ (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (d : Fin K → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)),
        PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) q
          (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g) u ∧
        (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
          PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
            (u k.castSucc) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k) (w k)) ∧
        (∀ k v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
          inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        (∀ k, ‖d k‖ ≤ ‖w k‖ ^ (p.val - 1) + C₁ * |M|) ∧
        (∀ k, ‖u k‖ ^ 2 ≤ ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
        (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) ≤
          ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate ∧
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
          ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate ∧
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖d k‖ ^ p.conjugate) ≤
          Cδ * (‖q‖ ^ 2 + (T - b) * |M| ^ p.conjugate) := by
  classical
  obtain ⟨C₁, C₀, hC₁, hC₀, hU⟩ := PParabolic.Existence.Internal.Evolution.exists_uniform_euler_estimate_constants hn ho hb p
  obtain ⟨Cp, hCp, hP⟩ := Wiener.exists_finite_euler_knot_estimate_constant hn ho hb p
  let C : ℝ := 2 * (C₀ + Cp)
  let A : ℝ := (2 : ℝ) ^ (p.conjugate - 1)
  let Cδ : ℝ := A * (1 + C + C₁ ^ p.conjugate)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (add_nonneg hC₀ hCp)
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hCpow : 0 ≤ C₁ ^ p.conjugate := Real.rpow_nonneg hC₁ _
  have hδ : 0 ≤ Cδ := mul_nonneg hA (add_nonneg (add_nonneg zero_le_one hC) hCpow)
  refine ⟨C₁, C, Cδ, hC₁, hC, hδ, ?_⟩
  intro hp hDboundary b T hbt q M g hg K hK
  obtain ⟨u, w, hu, hw, he, hd⟩ := hU hp hDboundary b T hbt q M g hg K hK
  let d (k : Fin K) := (hd k).exists.choose
  have hds (k : Fin K) :
      (∀ v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
        inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
      ‖d k‖ ≤ ‖w k‖ ^ (p.val - 1) + C₁ * |M| := (hd k).exists.choose_spec
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hS : 0 ≤ T - b := (sub_pos.mpr hbt).le
  have hMpow : 0 ≤ |M| ^ p.conjugate := Real.rpow_nonneg (abs_nonneg M) _
  have hj : 0 ≤ ∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖w k‖ ^ p.val :=
    mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hend : 0 ≤ ‖u (Fin.last K)‖ ^ 2 := sq_nonneg _
  have hCC₀ : 2 * C₀ ≤ C := by dsimp only [C]; linarith only [hCp]
  have hCCp : 2 * Cp ≤ C := by dsimp only [C]; linarith only [hC₀]
  have hbudget : ‖q‖ ^ 2 + 2 * C₀ * (T - b) * |M| ^ p.conjugate ≤
      ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate :=
    add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC₀ hS) hMpow) _
  have hV : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
      ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate := by
    apply le_trans _ hbudget
    linarith only [he, hj, hend]
  have hJ : (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) ≤
      ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate := by
    apply le_trans _ hbudget
    linarith only [he, hv, hend]
  have hH (k : Fin (K + 1)) :
      ‖u k‖ ^ 2 ≤ ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate := by
    have hk := hP hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) hh K M q _ u
      (fun j => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt hK j)) hu k
    rw [mul_comm (K : ℝ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK] at hk
    exact hk.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCp hS) hMpow) _)
  refine ⟨u, w, d, hu, hw, fun k => (hds k).1, fun k => (hds k).2, hH, hJ, hV, ?_⟩
  have hdSum := Wiener.euler_dual_weighted_sum_le p hh.le hC₁ (abs_nonneg M)
    (fun k => ‖w k‖) (fun k => ‖d k‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun k => (hds k).2)
  rw [mul_comm (K : ℝ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK] at hdSum
  have hQ : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
  have hB : 0 ≤ (T - b) * |M| ^ p.conjugate := mul_nonneg hS hMpow
  have hQB : ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate +
      C₁ ^ p.conjugate * (T - b) * |M| ^ p.conjugate ≤
      (1 + C + C₁ ^ p.conjugate) * (‖q‖ ^ 2 + (T - b) * |M| ^ p.conjugate) := by
    nlinarith only [mul_nonneg hC hQ, mul_nonneg hCpow hQ, hB]
  calc
    _ ≤ A * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖w k‖ ^ p.val) +
        C₁ ^ p.conjugate * (T - b) * |M| ^ p.conjugate) := hdSum
    _ ≤ A * (‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate +
        C₁ ^ p.conjugate * (T - b) * |M| ^ p.conjugate) :=
      mul_le_mul_of_nonneg_left (add_le_add hV le_rfl) hA
    _ ≤ A * ((1 + C + C₁ ^ p.conjugate) *
        (‖q‖ ^ 2 + (T - b) * |M| ^ p.conjugate)) := mul_le_mul_of_nonneg_left hQB hA
    _ = _ := (mul_assoc _ _ _).symm

end Evolution
end Wiener
end
