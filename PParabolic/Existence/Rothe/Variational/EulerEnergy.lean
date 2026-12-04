/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerDirichlet
public import PParabolic.Existence.Rothe.Variational.PairingIntegrability
public import PParabolic.Existence.Rothe.Variational.StepFunctional
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Exact energy identities obtained by testing the actual Euler equations. -/
public section

open MeasureTheory
noncomputable section
namespace Wiener

theorem _root_.PParabolic.Existence.Internal.inner_pFlux_self {n : ℕ} (p : PParabolic.Exponent) (z : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.Equation.pFlux p z) z = ‖z‖ ^ p.val := by
  by_cases hz : z = 0
  · simp only [hz, PParabolic.Equation.Internal.pFlux_zero, inner_zero_right, norm_zero, Real.zero_rpow p.pos.ne']
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [PParabolic.Equation.pFlux, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hn]
  congr 1
  ring

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x))
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp u.gradientLp) (Lp.memLp v.gradientLp)

/-- The gradient energy is integrable throughout the range p > 1. -/
private theorem DirichletSpace.integrable_gradient_energy
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => ‖u.gradientLp x‖ ^ p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  simpa only [PParabolic.Existence.Internal.inner_pFlux_self] using PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p u u

private theorem DirichletSpace.integral_flux_self_eq_integral
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (u.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, ‖u.gradientLp x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  simp only [PParabolic.Existence.Internal.inner_pFlux_self]

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integral_flux_self_eq_norm
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (u.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ‖u‖ ^ p.val := by
  rw [(Wiener.DirichletSpace.integral_flux_self_eq_integral (u := u)), PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow,
    PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_reaction_pairing
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x))
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.Existence.Internal.integrable_euler_reaction_pairing hb hf
    ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp).symm u)
    ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp).symm v)

/-- The exact one-step calculation allows arbitrary previous L2 data and reaction. -/
theorem _root_.PParabolic.Existence.Internal.dirichlet_euler_energy_step (h : ℝ) (hh : 0 < h) (q : PParabolic.FunctionSpaces.ValueLp D)
    (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (heq : PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u) :
    (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q‖ ^ 2 + h * ‖u‖ ^ p.val =
      (1 / 2 : ℝ) * ‖q‖ ^ 2 +
        h * ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have ht := heq u
  rw [u.integral_flux_self_eq_norm] at ht
  have hi : inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)) =
      (‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)‖ ^ 2 - ‖q‖ ^ 2 + ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q‖ ^ 2) / 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hs := norm_sub_sq_real ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)) q
    have hc := real_inner_comm q ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp))
    linarith only [hs, hc]
  rw [hi] at ht
  have ht' := congrArg (fun a : ℝ => h * a) ht
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at ht'
  linarith only [ht']

/-- Finite summation of actual per-step equations. The initial datum is only in H.
The index `k` denotes source step `k+1`; every prefix length is allowed. -/
theorem _root_.PParabolic.Existence.Internal.dirichlet_euler_energy_telescope (h : ℝ) (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) (u : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : ℕ → PParabolic.Space n → ℝ → ℝ) (K : ℕ)
    (heq : ∀ k < K, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h
      (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp)) (f k) (u k)) :
    (1 / 2 : ℝ) * ‖(if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp))‖ ^ 2 +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
        ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) - (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))‖ ^ 2) +
      h * (∑ k ∈ Finset.range K, ‖u k‖ ^ p.val) =
      (1 / 2 : ℝ) * ‖q‖ ^ 2 + h * (∑ k ∈ Finset.range K,
        ∫ x, f k x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  induction K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, ite_true, mul_zero, add_zero]
  | succ K ih =>
    have hprev := ih (fun k hk => heq k (Nat.lt_succ_of_lt hk))
    have hstep := PParabolic.Existence.Internal.dirichlet_euler_energy_step hn ho hb p hp h hh
      (if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp)) (f K) (u K)
      (heq K (Nat.lt_succ_self K))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    linarith only [hprev, hstep]

end Wiener
