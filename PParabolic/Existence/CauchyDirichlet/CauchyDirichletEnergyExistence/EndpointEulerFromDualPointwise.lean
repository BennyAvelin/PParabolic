/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointEulerFamily
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointSourceData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Source Euler and forcing data give the endpoint prerequisites on the same family. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_euler_from_dual {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (hdual : ∀ N : ℕ, knots N 0 = 0 ∧ ∀ k : Fin (N + 1),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc)) +
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ)) k =
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k) :
  (∀ N : ℕ,
    (knots N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
            ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v -
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0)) := by
  intro N
  refine ⟨(hdual N).1, ?_⟩
  intro k v
  have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_step_unscaled hn p hD hDb hab F N (knots N) k ((hdual N).2 k) v
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_euler_recombine hn p hD hDb hab F N (knots N) k v hs
end Wiener.Resolutivity.Dirichlet
end
