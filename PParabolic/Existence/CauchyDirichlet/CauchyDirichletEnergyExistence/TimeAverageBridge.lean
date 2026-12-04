/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The two presentations of the source uniform time-cell averages coincide. -/
@[expose] public section
open MeasureTheory Set Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_uniform_nodes_eq_time {a b : ℝ} (hab : a < b) (j : ℕ)
    (k : Fin (j + 2)) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ j) k).val := by
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, Nat.cast_succ]
  ring

/-- The real-coordinate and actual-time cell-average profiles agree at every
interior time, including all internal partition points. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cellAverageProfile_eq_timeProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) (j : ℕ) (f : ℝ → E) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ j) (fun s => f s.val) t := by
  let hN := Nat.zero_lt_succ j
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t
  have hk := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab hN t
  change (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val < t.val ∧
    t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val at hk
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile, Finset.sum_eq_single k]
  · rw [if_pos]
    · rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
      change (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)⁻¹ •
        (∫ s in Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ), f s) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun s => f s.val) k
      rw [Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j k.succ,
        Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j k.castSucc, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
      change _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j + 1))⁻¹ • ∫ s,
        f s.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
    · change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc < t.val ∧
        t.val ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ
      rw [Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j k.castSucc,
        Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j k.succ]
      exact hk
  · intro i _ hik
    have hnot : t.val ∉ Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j i.castSucc)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j i.succ) := by
      intro hi
      have hi' : (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t) = i :=
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab hN t i).mpr (by
          change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j i.castSucc < t.val ∧
            t.val ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j i.succ at hi
          rw [Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j i.castSucc,
            Wiener.Resolutivity.Dirichlet.dd12_uniform_nodes_eq_time hab j i.succ] at hi
          exact hi)
      exact hik (hi'.symm)
    exact if_neg hnot
  · intro hk'
    exact (hk' (Finset.mem_univ k)).elim
end Wiener.Resolutivity.Dirichlet
end
