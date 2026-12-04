/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The terminal estimate obtained by testing all Euler knots. -/
@[expose] public section
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- Summing the tested difference equations retains the nonnegative increments. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_knot_sum_terminal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} (tau : ℝ) (htau : 0 < tau)
    (u : Fin (K + 1) → H) (hu0 : u 0 = 0) (B q : Fin K → ℝ)
    (heq : ∀ k : Fin K,
      tau⁻¹ * inner ℝ (u k.succ - u k.castSucc) (u k.succ) + B k = q k) :
    tau * (∑ k, B k) + (1 / 2 : ℝ) * ‖u (Fin.last K)‖ ^ 2 +
      (∑ k : Fin K, (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2) =
      tau * ∑ k, q k := by
  let A : Fin (K + 1) → ℝ := fun j => (1 / 2 : ℝ) * ‖u j‖ ^ 2
  let J : Fin K → ℝ := fun k => (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2
  let L : Fin K → ℝ := fun k => tau * (q k - B k)
  have hstep (k : Fin K) : A k.succ + J k = A k.castSucc + L k := by
    have hi := PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_hilbert_increment_identity (u k.succ) (u k.castSucc)
    have hs := heq k
    have he : tau * (tau⁻¹ * inner ℝ (u k.succ - u k.castSucc) (u k.succ)) =
        inner ℝ (u k.succ - u k.castSucc) (u k.succ) := by
      rw [← mul_assoc, mul_inv_cancel₀ htau.ne', one_mul]
    have hs' := congrArg (fun x : ℝ => tau * x) hs
    rw [mul_add, he] at hs'
    dsimp only [A, J, L]
    nlinarith only [hi, hs']
  have hforward := PParabolic.Existence.Internal.Replacement.finite_energy_prefix A J (fun _ => 0) L
    (fun k => by have h := hstep k; linarith only [h]) (Fin.last K)
  have hreverse := PParabolic.Existence.Internal.Replacement.finite_energy_prefix (fun j => -A j)
    (fun k => -J k) (fun _ => 0) (fun k => -L k)
    (fun k => by have h := hstep k; linarith only [h]) (Fin.last K)
  rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at hforward hreverse
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at hforward hreverse
  have hA0 : A 0 = 0 := by simp only [A, hu0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  rw [hA0] at hforward hreverse
  have hsum : ∑ k : Fin K, L k = tau * (∑ k, q k) - tau * (∑ k, B k) := by
    simp only [L, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum] at hforward hreverse
  dsimp only [A, J] at hforward hreverse
  linarith only [hforward, hreverse]

end Wiener.Resolutivity.Dirichlet
end
