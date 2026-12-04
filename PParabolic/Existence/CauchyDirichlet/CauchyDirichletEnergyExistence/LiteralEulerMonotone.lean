/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiteralEulerCross
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyMonotone
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyProfileEq
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Discrete monotonicity for the literal source averages. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Literal source averaged pairings are nonnegative for every Euler path. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_euler_monotone {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    : ∀ j, 0 ≤ ∫ t,
      ((@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v (σ j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  intro j
  have hm := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_euler_monotone hn p hD hDb hab F
    (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) v
  have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_euler_flux_profile_eq hn p hD hDb hab F
    (σ j) (fun k => knots (σ j) k.succ)
  rw [hs]
  exact hm
end Wiener.Resolutivity.Dirichlet
end
