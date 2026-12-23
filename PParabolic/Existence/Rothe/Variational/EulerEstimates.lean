/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.Existence.Rothe.Variational.EulerEnergy
public import PParabolic.Existence.Reaction.FiniteEuler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.MeanInequalities
namespace Wiener
end Wiener


/-! Uniform source Euler energy estimates with arbitrary initial L2 data. -/
public section
open MeasureTheory
noncomputable section
namespace Wiener

/-- Scaled Young with its constant chosen before both nonnegative factors. -/
theorem _root_.PParabolic.Existence.Internal.exists_scaled_young_constant (p : PParabolic.Exponent) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M a : ℝ), 0 ≤ M → 0 ≤ a →
      M * C₁ * a ≤ (1 / 2 : ℝ) * a ^ p.val + C * M ^ p.conjugate := by
  have hc : p.val.HolderConjugate p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  let s : ℝ := (p.val / 2) ^ (1 / p.val)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos p.pos (by norm_num)) _
  have hsp : s ^ p.val = p.val / 2 := by
    dsimp only [s]
    rw [← Real.rpow_mul (div_nonneg p.pos.le (by norm_num)),
      one_div_mul_cancel p.pos.ne', Real.rpow_one]
  refine ⟨(C₁ / s) ^ p.conjugate / p.conjugate,
    div_nonneg (Real.rpow_nonneg (div_nonneg hC₁ hs.le) _) hc.symm.pos.le, ?_⟩
  intro M a hM ha
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hs.le ha)
    (mul_nonneg (div_nonneg hC₁ hs.le) hM) hc
  rw [Real.mul_rpow hs.le ha, hsp,
    Real.mul_rpow (div_nonneg hC₁ hs.le) hM] at hy
  have hleft : (s * a) * (C₁ / s * M) = M * C₁ * a := by
    field_simp
  rw [hleft] at hy
  have hfirst : (p.val / 2 * a ^ p.val) / p.val = (1 / 2 : ℝ) * a ^ p.val := by
    field_simp [p.pos.ne']
  rw [hfirst] at hy
  calc
    M * C₁ * a ≤ (1 / 2 : ℝ) * a ^ p.val +
      ((C₁ / s) ^ p.conjugate * M ^ p.conjugate) / p.conjugate := hy
    _ = (1 / 2 : ℝ) * a ^ p.val +
      ((C₁ / s) ^ p.conjugate / p.conjugate) * M ^ p.conjugate := by ring

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)

/-- The actual bounded spatial reaction acts with the source L1 constant.
Using |M| also covers real bounds on null domains without a positivity premise. -/
private theorem exists_reaction_pairing_constant :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ), PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      ∀ u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      |∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
        |M| * C₁ * ‖v‖ := by
  obtain ⟨C₁, hC₁, hL⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_toValueLp_le hn p ho hb
  refine ⟨C₁, hC₁, ?_⟩
  intro hp M f hf u v
  have hi := v.integrable_toValueLp hp
  calc
    |∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
        ∫ x, ‖f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)‖ ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun x => f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (μ := PParabolic.FunctionSpaces.spatialMeasure D))
    _ ≤ ∫ x, |M| * |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_ae (PParabolic.FunctionSpaces.DirichletSpace.integrable_reaction_pairing hn ho hb p hp hf u v).norm
        (hi.abs.const_mul |M|)
      filter_upwards [hf.2] with x hx
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hx.1 _).trans (le_abs_self M)) (abs_nonneg _)
    _ = |M| * ∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_const_mul _ _
    _ ≤ |M| * (C₁ * ‖v‖) := mul_le_mul_of_nonneg_left (hL hp v) (abs_nonneg M)
    _ = |M| * C₁ * ‖v‖ := (mul_assoc _ _ _).symm

/-- Reaction work is absorbed into half the source gradient energy.
The constant depends only on dimension, domain and p, and precedes hp and all data. -/
private theorem exists_reaction_work_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ), PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ p.val + C * |M| ^ p.conjugate := by
  obtain ⟨C₁, hC₁, hR⟩ := exists_reaction_pairing_constant hn ho hb p
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.exists_scaled_young_constant p C₁ hC₁
  refine ⟨C, hC, ?_⟩
  intro hp M f hf u
  exact (le_abs_self _).trans ((hR hp M f hf u u).trans
    (hY |M| ‖u‖ (abs_nonneg M) (norm_nonneg u)))

/-- Uniform one-step estimate, with half-jump and half-gradient weights.
The previous datum is arbitrary in H and every positive mesh size is allowed. -/
private theorem exists_dirichlet_euler_step_estimate_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
      (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u →
      (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q‖ ^ 2 +
        (h / 2) * ‖u‖ ^ p.val ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * h * |M| ^ p.conjugate := by
  obtain ⟨C, hC, hR⟩ := exists_reaction_work_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh M q f u hf heq
  have hid := PParabolic.Existence.Internal.dirichlet_euler_energy_step hn ho hb p hp h hh q f u heq
  have hwork := mul_le_mul_of_nonneg_left (hR hp M f hf u) hh.le
  linarith only [hid, hwork]

/-- The one-step source estimate with its literal nonnegative forcing power. -/
private theorem exists_dirichlet_euler_step_estimate_constant_of_nonneg :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (M : ℝ), 0 ≤ M → ∀ (q : PParabolic.FunctionSpaces.ValueLp D)
      (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u →
      (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q‖ ^ 2 +
        (h / 2) * ‖u‖ ^ p.val ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * h * M ^ p.conjugate := by
  obtain ⟨C, hC, hE⟩ := exists_dirichlet_euler_step_estimate_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh M hM q f u hf heq
  simpa only [abs_of_nonneg hM] using hE hp h hh M q f u hf heq

/-- Every finite prefix obeys the source energy estimate, including the empty prefix.
The single constant precedes hp, h, K, M, arbitrary initial H data and reactions. -/
private theorem exists_dirichlet_euler_prefix_estimate_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (K : ℕ) (M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
      (u : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (f : ℕ → PParabolic.Space n → ℝ → ℝ),
      (∀ k < K, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k)) →
      (∀ k < K, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h
        (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp)) (f k) (u k)) →
      (1 / 2 : ℝ) * ‖(if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp))‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) - (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))‖ ^ 2) +
        (h / 2) * (∑ k ∈ Finset.range K, ‖u k‖ ^ p.val) ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (K : ℝ) * h * |M| ^ p.conjugate := by
  obtain ⟨C, hC, hR⟩ := exists_reaction_work_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh K M q u f hf heq
  have hid := PParabolic.Existence.Internal.dirichlet_euler_energy_telescope hn ho hb p hp h hh q u f K heq
  have hs := Finset.sum_le_sum (s := Finset.range K)
    (fun k hk => hR hp M (f k) (hf k (Finset.mem_range.mp hk)) (u k))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hwork := mul_le_mul_of_nonneg_left hs hh.le
  linarith only [hid, hwork]

/-- The exact source forcing power for nonnegative source bounds. -/
private theorem exists_reaction_work_constant_of_nonneg :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (M : ℝ), 0 ≤ M → ∀ (f : PParabolic.Space n → ℝ → ℝ),
      PParabolic.Equation.IsBoundedNonincreasingReaction D M f → ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ p.val + C * M ^ p.conjugate := by
  obtain ⟨C, hC, hR⟩ := exists_reaction_work_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp M hM f hf u
  simpa only [abs_of_nonneg hM] using hR hp M f hf u

/-- In dimension at least two, on a bounded open domain and for p > 2*n/(n+2), take Dirichlet Euler
steps of size h > 0 with bounded nonincreasing reactions of bound M ≥ 0. The squared terminal L²
norm and sum of squared L² increments each carry weight 1/2, and the sum of Dirichlet norms to
the power p carries weight h/2. Their total is bounded by half the squared initial L² norm plus
`C * K * h * M ^ p.conjugate`. -/
theorem _root_.PParabolic.Existence.Internal.exists_dirichlet_euler_prefix_estimate_constant_of_nonneg :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (K : ℕ) (M : ℝ), 0 ≤ M → ∀ (q : PParabolic.FunctionSpaces.ValueLp D)
      (u : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (f : ℕ → PParabolic.Space n → ℝ → ℝ),
      (∀ k < K, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k)) →
      (∀ k < K, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h
        (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp)) (f k) (u k)) →
      (1 / 2 : ℝ) * ‖(if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp))‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) - (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))‖ ^ 2) +
        (h / 2) * (∑ k ∈ Finset.range K, ‖u k‖ ^ p.val) ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (K : ℝ) * h * M ^ p.conjugate := by
  obtain ⟨C, hC, hE⟩ := Wiener.exists_dirichlet_euler_prefix_estimate_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh K M hM q u f hf heq
  simpa only [abs_of_nonneg hM] using hE hp h hh K M q u f hf heq

/-- Actual finite Euler chains have genuine V witnesses and the uniform energy bound.
The empty chain and arbitrary initial H data are included. -/
theorem _root_.PParabolic.Existence.Internal.exists_finite_dirichlet_euler_estimate_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (K : ℕ) (M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
      (f : Fin K → PParabolic.Space n → ℝ → ℝ) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D),
      (∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k)) →
      PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u →
      ∃ w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
          PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) (w k)) ∧
        (1 / 2 : ℝ) * ‖u (Fin.last K)‖ ^ 2 +
          (1 / 2 : ℝ) * (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) +
          (h / 2) * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
          (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (K : ℝ) * h * |M| ^ p.conjugate := by
  classical
  obtain ⟨C, hC, hE⟩ := Wiener.exists_dirichlet_euler_step_estimate_constant hn ho hb p
  refine ⟨C, hC, ?_⟩
  intro hp h hh K M q f u hf hu
  let w (k : Fin K) := (hu.step_existsUnique hn ho hb p hp k).exists.choose
  have hw (k : Fin K) : u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) (w k) :=
    (hu.step_existsUnique hn ho hb p hp k).exists.choose_spec
  refine ⟨w, hw, ?_⟩
  have hs (k : Fin K) := hE hp h hh M (u k.castSucc) (f k) (w k) (hf k) (hw k).2
  simp only [← (hw _).1] at hs
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hs k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have ht : (∑ k : Fin K, ‖u k.succ‖ ^ 2) -
      (∑ k : Fin K, ‖u k.castSucc‖ ^ 2) = ‖u (Fin.last K)‖ ^ 2 - ‖q‖ ^ 2 := by
    have hs' := Fin.sum_univ_succ (fun k => ‖u k‖ ^ 2)
    have hl := Fin.sum_univ_castSucc (fun k => ‖u k‖ ^ 2)
    rw [hu.1] at hs'
    linarith only [hs', hl]
  linarith only [hsum, ht]

end Wiener
