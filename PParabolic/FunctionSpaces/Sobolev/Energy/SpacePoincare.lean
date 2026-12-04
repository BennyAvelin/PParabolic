/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceCorrespondence
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-! Poincare and gradient-controlled value Cauchy sequences on the actual Euler graph. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener.EnergySpace

/-- The scalar Lp value class is uniformly controlled by the Euclidean gradient class. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.exists_value_poincare_constant
    {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.EnergySpace p D,
      ‖u.value_memLp.toLp (u.value : PParabolic.Space n → ℝ)‖ ≤ C * ‖u.gradient‖ := by
  obtain ⟨C, hC, hP⟩ :=
    PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_constant hDopen hDbounded p
  refine ⟨C, hC, ?_⟩
  intro u
  obtain ⟨w, hv, hg⟩ := u.represents
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae hv, eLpNorm_congr_ae hg]
  exact hP w

private theorem valueLp_sub
    {n : ℕ} {D : Set (PParabolic.Space n)} {p : PParabolic.Exponent} (hD : IsOpen D)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.sub hD u v).value_memLp.toLp ((PParabolic.FunctionSpaces.EnergySpace.sub hD u v).value : PParabolic.Space n → ℝ) =
      u.value_memLp.toLp (u.value : PParabolic.Space n → ℝ) -
        v.value_memLp.toLp (v.value : PParabolic.Space n → ℝ) := by
  apply Lp.ext
  have hl := (PParabolic.FunctionSpaces.EnergySpace.sub hD u v).value_memLp.coeFn_toLp
  have hr := Lp.coeFn_sub (u.value_memLp.toLp (u.value : PParabolic.Space n → ℝ))
    (v.value_memLp.toLp (v.value : PParabolic.Space n → ℝ))
  filter_upwards [hl, hr, u.value_memLp.coeFn_toLp, v.value_memLp.coeFn_toLp,
    Lp.coeFn_sub u.value v.value] with x hx hy hu hv hd
  rw [hx, hy, Pi.sub_apply, hu, hv]
  exact hd

/-- A gradient Cauchy sequence has a scalar Lp Cauchy sequence of actual values. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.cauchySeq_valueLp_of_gradient
    {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (uSeq : ℕ → PParabolic.FunctionSpaces.EnergySpace p D)
    (hg : CauchySeq (fun k => (uSeq k).gradient)) :
    CauchySeq (fun k => (uSeq k).value_memLp.toLp ((uSeq k).value : PParabolic.Space n → ℝ)) := by
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.EnergySpace.exists_value_poincare_constant hDopen hDbounded p
  have hdist (j k : ℕ) :
      dist ((uSeq j).value_memLp.toLp ((uSeq j).value : PParabolic.Space n → ℝ))
        ((uSeq k).value_memLp.toLp ((uSeq k).value : PParabolic.Space n → ℝ)) ≤
      C * dist (uSeq j).gradient (uSeq k).gradient := by
    have hh := hP (PParabolic.FunctionSpaces.EnergySpace.sub hDopen (uSeq j) (uSeq k))
    rw [Wiener.EnergySpace.valueLp_sub, PParabolic.FunctionSpaces.EnergySpace.gradient_sub] at hh
    simpa only [dist_eq_norm] using hh
  rw [Metric.cauchySeq_iff] at hg ⊢
  intro ε hε
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  obtain ⟨N, hN⟩ := hg (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨N, ?_⟩
  intro j hj k hk
  calc
    dist _ _ ≤ C * dist (uSeq j).gradient (uSeq k).gradient := hdist j k
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hN j hj k hk).le hC
    _ < (C + 1) * (ε / (C + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε hC1)
    _ = ε := by field_simp

end Wiener.EnergySpace
