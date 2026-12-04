/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxProfileBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyProfileEq
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.CellAverageApply
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyIntegrable
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Identification of endpoint cell fluxes with the weak-limit source family. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Each source flux profile evaluates to the endpoint's cell integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_source_flux_at {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab N g w t v =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F τ
          (w (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t).succ) v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t).castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t).succ) := by
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD
  have h1 := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_flux_profile_eq hn p hD hDb hab F g hg N w
  have h2 := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_euler_flux_profile_eq hn p hD hDb hab F N (fun k => w k.succ)
  have he := (congrFun h1 t).trans (congrFun h2 t)
  have hv := congrArg (fun L : StrongDual ℝ (PParabolic.MixedGraph p hD) => L v) he
  rw [hv]
  change @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
    a b hab (N + 1) (Nat.zero_lt_succ N)
    (fun τ => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F τ
      (w (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t).succ))
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t) v = _
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_average_apply (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    a b hab (N + 1) (Nat.zero_lt_succ N) _
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable hn p hD hDb F _) _ v
end Wiener.Resolutivity.Dirichlet
end
