/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.Affine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Finite log iteration, with an explicit convergent envelope. These are scalar
helpers: the energy and Sobolev arguments must establish their recurrences. -/

public section
noncomputable section

open Filter Finset
open scoped Topology

namespace Wiener.LocalEnergy.Moser.Iteration

/-- Unroll the affine inequality without discarding any constant term. -/
private theorem log_recurrence_finite {a : ℝ} {x d : ℕ → ℝ}
    (ha : 0 < a) (hstep : ∀ j, x (j+1) ≤ a*x j + d j) (n : ℕ) :
    x n / a^n ≤ x 0 + ∑ j ∈ range n, d j / a^(j+1) := by
  induction n with
  | zero => simp only [pow_zero, div_one, range_zero, sum_empty, add_zero, le_refl]
  | succ n ih =>
    have hdiv := (div_le_div_of_nonneg_right (hstep n) (le_of_lt (pow_pos ha (n+1))))
    have halg : (a*x n+d n)/a^(n+1) = x n/a^n + d n/a^(n+1) := by
      rw [pow_succ]
      field_simp
    rw [halg] at hdiv
    rw [sum_range_succ]
    linarith only [hdiv, ih]

/-- A convergent upper envelope for the normalized logarithms. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.log_recurrence_envelope {a m0 rstar : ℝ} {x d : ℕ → ℝ}
    (ha : 1 < a) (hm : rstar < m0)
    (hpos : ∀ j, 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)
    (hstep : ∀ j, x (j+1) ≤ a*x j + d j)
    (hsum : Summable (fun j => d j / a^(j+1))) :
    ∃ B : ℕ → ℝ,
      (∀ j, x j / PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j ≤ B j) ∧
      Tendsto B atTop
        (𝓝 ((x 0 + ∑' j, d j/a^(j+1))/(m0-rstar))) := by
  refine ⟨fun n => (x 0+∑ j ∈ range n, d j/a^(j+1)) *
    (a^n/PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar n), ?_, ?_⟩
  · intro n
    have h := mul_le_mul_of_nonneg_right
      (Wiener.LocalEnergy.Moser.Iteration.log_recurrence_finite (lt_trans zero_lt_one ha) hstep n)
      (div_nonneg (pow_nonneg (le_of_lt (lt_trans zero_lt_one ha)) n) (hpos n).le)
    have heq : x n / PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar n =
        (x n/a^n)*(a^n/PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar n) := by
      field_simp
    rw [heq]
    exact h
  · convert (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).mul
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.tendsto_pow_div_affineExponent ha hm) using 1
    simp only [div_eq_mul_inv]

/-- Polynomial-in-index log costs are summable with the exact Moser weights. -/
private theorem summable_log_cost {a C G : ℝ} (ha : 1 < a) :
    Summable (fun j : ℕ => (C*(1+(j:ℝ))+G)/a^(j+1)) := by
  have hw := (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.summable_weighted_geometric ha).mul_left (C/a)
  have hg := (summable_geometric_of_lt_one
    (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one ha)))
    (inv_lt_one_of_one_lt₀ ha)).mul_left (G/a)
  apply (hw.add hg).congr
  intro j
  rw [pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Exact logarithmic costs, keeping the gap contribution separate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.hasSum_affine_log_cost {a : ℝ} (ha : 1 < a) (U V : ℝ) :
    HasSum (fun j : ℕ => a*(U+(j:ℝ)*V)/a^(j+1))
      (U*a/(a-1)+V*a/(a-1)^2) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hi0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hi1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hg := (hasSum_geometric_of_lt_one hi0 hi1).mul_left U
  have hn := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖a⁻¹‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hi0])).mul_left V
  have h := hg.add hn
  have hterms : (fun j : ℕ => U*(a⁻¹)^j+V*((j:ℝ)*(a⁻¹)^j)) =
      (fun j : ℕ => a*(U+(j:ℝ)*V)/a^(j+1)) := by
    funext j
    rw [pow_succ, inv_pow]
    field_simp
  rw [hterms] at h
  have hvalue : U*(1-a⁻¹)⁻¹+V*(a⁻¹/(1-a⁻¹)^2) =
      U*a/(a-1)+V*a/(a-1)^2 := by
    field_simp
  rw [hvalue] at h
  exact h

/-- Exact finite constant product, without an opaque product-bound assumption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.log_finite_product {c w : ℕ → ℝ} (hc : ∀ j, 0 < c j) (n : ℕ) :
    Real.log (∏ j ∈ range n, (c j)^(w j)) =
      ∑ j ∈ range n, w j * Real.log (c j) := by
  rw [Real.log_prod (fun j _ => ne_of_gt (Real.rpow_pos_of_pos (hc j) _))]
  apply sum_congr rfl
  intro j _
  exact Real.log_rpow (hc j) (w j)

end Wiener.LocalEnergy.Moser.Iteration
