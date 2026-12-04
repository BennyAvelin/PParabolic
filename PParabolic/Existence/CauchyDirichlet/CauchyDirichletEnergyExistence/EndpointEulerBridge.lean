/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerFamilyUnscaled
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointCellIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointRecombineScalar
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The endpoint source equation follows from the same uniform time partition. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Recombine the integrable cell terms in the endpoint's source equation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_euler_recombine {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD) (k : Fin (N + 1))
    (v : PParabolic.MixedGraph p hD)
    (hs : inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) = 0 := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
  have hi := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_cell_flux_integrable hn p hD hDb hab F N (w k.succ) v k
  have hj := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_cell_forcing_integrable hn p hD hDb hab F N v k
  have hh := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_recombine_scalar μ
    (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v)
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v) hi hj hs
  rw [map_sub] at hh
  exact hh
end Wiener.Resolutivity.Dirichlet
end
