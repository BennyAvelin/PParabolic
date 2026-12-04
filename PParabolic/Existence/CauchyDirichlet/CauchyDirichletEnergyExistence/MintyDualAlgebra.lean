/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Algebraic rearrangement of the variational expression. -/
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A four-term variational inequality is the same dual inequality. -/
private theorem dd12_minty_dual_algebra {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b B : StrongDual ℝ V) (u v : V)
    (h : 0 ≤ b u - b v - B u + B v) : 0 ≤ (b - B) (u - v) := by
  simp only [sub_apply, map_sub]
  linarith only [h]
/-- Transport four source pairing values through the dual expression. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_dual_algebra_transfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b B : StrongDual ℝ V) (u v : V) (A F G K : ℝ)
    (hA : b u = A) (hF : b v = F) (hG : B u = G) (hK : B v = K)
    (h : 0 ≤ A - F - G + K) : 0 ≤ (b - B) (u - v) := by
  apply Wiener.Resolutivity.Dirichlet.dd12_minty_dual_algebra
  rw [hA, hF, hG, hK]
  exact h
/-- Equality of duals transports their represented scalar pairings. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_dual_evaluation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b B : StrongDual ℝ V) (v : V) (A C : ℝ)
    (h : b = B) (hA : b v = A) (hC : B v = C) : A = C := by
  rw [← hA, ← hC, h]
end Wiener.Resolutivity.Dirichlet
end
